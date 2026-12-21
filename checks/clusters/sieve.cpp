// Two finite loops for rank.py. This program never sees a seven-point set.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <numeric>
#include <string>
#include <tuple>
#include <vector>

using I = std::int64_t;
constexpr int height = 6000;

void collisions() {
    // At k = p^j toggle p on all multiples of k.
    std::vector<I> sf(2*height + 1, 1);
    std::vector<bool> composite(sf.size());
    for (I p = 2; p <= 2*height; ++p) {
        if (composite[p]) continue;
        for (I j = 2*p; j <= 2*height; j += p) composite[j] = true;
        for (I k = p; k <= 2*height; k *= p) {
            for (I j = k; j <= 2*height; j += k)
                sf[j] = sf[j] % p ? sf[j]*p : sf[j]/p;
        }
    }
    // p, q, p-q, p+q are pairwise coprime. Their product is below 6000^4.
    std::vector<std::tuple<I,int,int>> pool;
    for (int p = 2; p <= height; ++p)
        for (int q = 1 + p%2; q < p; q += 2)
            if (std::gcd(p,q) == 1)
                pool.emplace_back(sf[p]*sf[q]*sf[p-q]*sf[p+q], p, q);
    std::sort(pool.begin(), pool.end());
    for (std::size_t i = 0; i < pool.size(); ++i) {
        const auto [key,p,q] = pool[i];
        for (std::size_t j = i+1; j < pool.size(); ++j) {
            const auto [next,r,s] = pool[j];
            if (next != key) break;
            std::cout << p << ' ' << q << ' ' << r << ' ' << s << '\n';
        }
    }
}

// Necessary tests ONLY for the rational SUM length. The actual ten
// congruences on the difference, and the exact sum test, are in rank.py.
constexpr int primes[] = {31019,31039,31051,31063,31079,31091,31123,31139,
    31147,31151,31159,31183,31219,31223,31231,31247,31259,31267,31271,
    31307,31319,31327,31379};
constexpr std::size_t count = std::size(primes);
bool square[count][32000];

struct Residue { int x, y, norm; };
using Table = std::array<Residue, count>;

int inverse(I x, int p) {
    I r = 1;
    for (int k = p-2; k; k /= 2, x = x*x%p)
        if (k%2) r = r*x%p;
    return int(r);
}

template<std::size_t i = 0>
bool possible(const Table& a, const Table& b) {
    if constexpr (i == count) return true;
    else {
        const auto [x,y,n] = a[i];
        const auto [u,v,m] = b[i];
        constexpr int p = primes[i];
        // 2*32000^2 fits in a signed 32-bit int. Skip primes dividing a denominator.
        if (n >= 0 && m >= 0 && !square[i][(n+m+2*((x*u+y*v)%p))%p]) return false;
        return possible<i+1>(a,b);
    }
}

void sums() {
    for (std::size_t i = 0; i < count; ++i) {
        int p = primes[i];
        for (int t = 2; t*t <= p; ++t) if (p%t == 0) std::abort();
        for (int t = 0; t < p; ++t) square[i][t*t%p] = true;
    }
    std::vector<Table> z, reflected;
    I a,b,d;
    while (std::cin >> a >> b >> d) {
        Table l, r;
        for (std::size_t i = 0; i < count; ++i) {
            int p = primes[i], e = inverse(d%p,p);
            int x = int(a%p*e%p), y = int(b%p*e%p);
            int n = e ? (x*x+y*y)%p : -1;
            l[i] = {x,y,n};
            r[i] = {p-x,y,n};
        }
        z.push_back(l);
        reflected.push_back(r);
    }
    for (std::size_t i = 0; i < z.size(); ++i)
        for (std::size_t j = i+1; j < z.size(); ++j) {
            if (possible(z[i],z[j])) std::cout << i << ' ' << j << " 1\n";
            if (possible(z[i],reflected[j])) std::cout << i << ' ' << j << " -1\n";
        }
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    if (argc != 2) return 1;
    if (std::string(argv[1]) == "collisions") collisions();
    else if (std::string(argv[1]) == "sums") sums();
    else return 1;
    return !std::cout;
}
