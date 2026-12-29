from colexpair import logprice
from prefixprice import check

if __name__ == "__main__":
    check(logprice, "pairprice.txt", 426482322)
