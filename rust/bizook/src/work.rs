//! Optional indexed parallel work. Scheduling never changes transcript order.
//! Adaptation of the independent-lane/chunk scheduling used by Flock's PCS.
pub(crate) fn chunks<T: Send>(
    data: &mut [T],
    size: usize,
    minimum: usize,
    work: impl Fn(usize, &mut [T]) + Sync + Send,
) {
    #[cfg(feature = "parallel")]
    if data.len() >= minimum {
        use rayon::prelude::*;
        data.par_chunks_mut(size)
            .enumerate()
            .for_each(|(i, chunk)| work(i, chunk));
        return;
    }
    let _ = minimum;
    data.chunks_mut(size)
        .enumerate()
        .for_each(|(i, chunk)| work(i, chunk));
}
