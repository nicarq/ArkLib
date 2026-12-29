# Six disjoint bases

Take a uniformly chosen member of any family of 2^98 weight-31 binary strings of length 128, including the first 2^98 in colex order. For each cyclic start form 96 columns by sliding a length-eight window one bit at a time. For any fixed 16 starts, the chance some start lacks six disjoint bases of F₂⁸ is < 2^-16. Even for all 128 starts the failure probability is < 2^-13.

Count exceptional strings in the entire weight layer and divide by 2^98. This permits rotating each individual counting problem to start zero. The matroid union rank formula applied to six copies of the vector matroid gives rank 48 if, for every codimension-r subspace K, the number N(K) of columns outside K is at least 6r. Indeed the formula minimizes 6 rank(A) + |E∖A| over subsets A of the 96 indexed columns E, so use K = span(A). Rank 48 forces six disjoint independent sets of size eight.

Exclude every string with some cyclic 96-bit interval containing fewer than 11 ones, at cost M = 128 Σ_{i=0}^{10} C(96,i) C(32,31−i). Every coordinate form then has weight at least 11 on the columns.

For r = 1,2,3,4 respectively put L = 6,8,10,14. Write w(u) = N(ker u). If N(K) ≤ 6r−1, summing w(u) over the nonzero annihilators of K gives 2^(r−1) N(K), by evaluating a nonzero functional on the r-dimensional annihilator for each outside column. At most r coordinate forms lie in that annihilator. Therefore summing max(0,L−w(u)) over all 247 non-coordinate nonzero forms yields at least

    D = (2^r−1)L − 2^(r−1)(6r−1) − r max(0,L−11).

D is respectively 1,2,2,14. Sum the deficits over all strings and divide by D to obtain the per-start bound B_r.

For r = 5,6,7,8 take B_r to be the sum over all codimension-r subspaces of the counts with N(K) < 6r. Let C count strings with N({0}) < 42. These strings already fail r = 8, and each occurs in all 255 codimension-seven counts. The total count for s starts is thus at most

    M + s (Σ_{r=1}^8 B_r − 255 C).

Run `python3 bases.py` here. Rows 1 through 8 are B_r and row 9 is C. All inequalities use integers or exact fractions. The final logarithms are for display only.

For each kernel, count strings by scanning 103 bits, retaining the number of ones up to 31, the number of completed windows outside the kernel below the relevant cutoff, and the longest suffix that is a proper prefix of a kernel word. A leading sentinel bit encodes each prefix. Appending a bit completes a kernel word exactly when the previous suffix has length seven and the extension is in the kernel. Drop leading bits until the remaining suffix is a proper prefix again. Every other candidate suffix is a suffix of this one. Multiply terminal counts with i ones by C(25,31−i). Each state count is ≤ 2^103, each completed histogram bin ≤ C(128,31) < 2^99, and even 97155 full layer counts fit in 128 bits.

Enumerate each subspace once by adjoining the least vector of a new coset, in strictly increasing order. This sequence is unique because at each step the chosen vector is the least remaining vector of the eventual space. Indeed later cosets have larger minima. Reversal exchanges a kernel and its bit-reversed kernel with identical counts by reversing the scanned 103 bits. Check multiplicities against the Gaussian binomial coefficients.
