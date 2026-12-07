// Parallel memory bandwidth probe: per-thread private buffers, pre-faulted.
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <omp.h>
#include <immintrin.h>
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
int main(int argc,char**argv){
  int nt=argc>1?atoi(argv[1]):16; size_t sz=(size_t)(argc>2?atoi(argv[2]):192)<<20; int reps=5;
  omp_set_num_threads(nt);
  uint8_t**a=malloc(nt*sizeof*a),**b=malloc(nt*sizeof*b);
  #pragma omp parallel
  { int t=omp_get_thread_num(); a[t]=aligned_alloc(64,sz); b[t]=aligned_alloc(64,sz); memset(a[t],1,sz); memset(b[t],2,sz); }
  double best[4]={1e9,1e9,1e9,1e9}; volatile uint64_t sink=0;
  for(int r=0;r<reps;r++){
    double t0=now();
    #pragma omp parallel
    { int t=omp_get_thread_num(); __m512i s=_mm512_setzero_si512(); for(size_t i=0;i<sz;i+=64) s=_mm512_xor_si512(s,_mm512_load_si512(a[t]+i)); sink+=_mm512_reduce_add_epi64(s); }
    double t1=now(); if(t1-t0<best[0])best[0]=t1-t0;
    t0=now();
    #pragma omp parallel
    { int t=omp_get_thread_num(); __m512i v=_mm512_set1_epi8(r); for(size_t i=0;i<sz;i+=64) _mm512_store_si512(a[t]+i,v); }
    t1=now(); if(t1-t0<best[1])best[1]=t1-t0;
    t0=now();
    #pragma omp parallel
    { int t=omp_get_thread_num(); __m512i v=_mm512_set1_epi8(r); for(size_t i=0;i<sz;i+=64) _mm512_stream_si512((void*)(a[t]+i),v); _mm_sfence(); }
    t1=now(); if(t1-t0<best[2])best[2]=t1-t0;
    t0=now();
    #pragma omp parallel
    { int t=omp_get_thread_num(); for(size_t i=0;i<sz;i+=64) _mm512_stream_si512((void*)(b[t]+i),_mm512_load_si512(a[t]+i)); _mm_sfence(); }
    t1=now(); if(t1-t0<best[3])best[3]=t1-t0;
  }
  double gb=(double)sz*nt/1e9;
  printf("threads %2d  buf %zu MiB each: read %.1f GB/s | write(regular) %.1f GB/s | write(NT) %.1f GB/s | copy(NT) %.1f GB/s (read+write %.1f)\n",nt,sz>>20,gb/best[0],gb/best[1],gb/best[2],gb/best[3],2*gb/best[3]);
  return 0;}
