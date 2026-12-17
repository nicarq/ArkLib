from math import comb


def weights():
    positions = 2**87
    ones = comb(64, 31)
    outer = ones*comb(33, 10)
    assert positions <= outer
    assert 1000*(31*positions+64*ones) < 485*64*positions
    assert 1000*10*outer < 167*64*positions
    assert 31*outer-64*(outer-positions) > 10*outer
    return [167, 485, 696, 485, 167]


def power(p, n):
    result = [p[0]**n]
    for k in range(1, 4*n+1):
        value = sum(((n+1)*j-k)*p[j]*result[k-j] for j in range(1, min(4, k)+1))
        coeff, rem = divmod(value, k*p[0])
        assert rem == 0 and coeff > 0
        result.append(coeff)
    assert result == result[::-1] and sum(result) == 2000**n
    assert all(result[i] <= result[i+1] for i in range(2*n))
    return result


def high_digits():
    n = 1024
    g = power(weights(), n)
    assert 3*(1+8+64) == 219 and 4*(1+8+64) == 292
    assert (n-956)*2 < 220
    cost = 64*(sum(g[2*n+220:])+sum(g[2*n+293:]))
    assert cost*10**12 < 5156*2000**n
    return cost, 2000**n


if __name__ == "__main__":
    p, d = high_digits()
    print("probability of a nonzero digit at indices 3 through 5 below",
          (p*10**12+d-1)//d, "per trillion for one fixed column")
