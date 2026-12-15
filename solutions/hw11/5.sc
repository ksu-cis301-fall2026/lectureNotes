// #Sireum #Logika

import org.sireum._

//multiple functions, global invariants
var coins: Z = 0
var quarters: Z = 0
var dimes: Z = 0
var nickels: Z = 0
var pennies: Z = 0
var amount: Z = 0

@spec def inv = Invariant(
  coins == quarters + dimes + nickels + pennies,
  amount == 25*quarters + 10*dimes + 5*nickels + pennies,
  quarters >= 0,
  dimes >= 0,
  nickels >= 0,
  pennies >= 0
)

def addQuarters(count: Z): Unit = {
  Contract(
    Requires(count >= 0),
    Modifies(quarters, amount, coins),
    Ensures(
      quarters == In(quarters) + count,
      amount == In(amount) + 25*count,
      coins == In(coins) + count
    )
  )

  quarters = quarters + count
  amount = amount + 25*count
  coins = coins + count
}

def addDimes(count: Z): Unit = {
  Contract(
    Requires(count >= 0),
    Modifies(dimes, amount, coins),
    Ensures(
      dimes == In(dimes) + count,
      amount == In(amount) + 10*count,
      coins == In(coins) + count
    )
  )

  dimes = dimes + count
  amount = amount + 10*count
  coins = coins + count
}

def addNickels(count: Z): Unit = {
  Contract(
    Requires(count >= 0),
    Modifies(nickels, amount, coins),
    Ensures(
      nickels == In(nickels) + count,
      amount == In(amount) + 5*count,
      coins == In(coins) + count
    )
  )

  nickels = nickels + count
  amount = amount + 5*count
  coins = coins + count
}

def addPennies(count: Z): Unit = {
  Contract(
    Requires(count >= 0),
    Modifies(pennies, amount, coins),
    Ensures(
      pennies == In(pennies) + count,
      amount == In(amount) + count,
      coins == In(coins) + count
    )
  )

  pennies = pennies + count
  amount = amount + count
  coins = coins + count
}

def takeQuarters(count: Z): Unit = {
  Contract(
    Requires(
      count >= 0,
      count <= quarters
    ),
    Modifies(quarters, amount, coins),
    Ensures(
      quarters == In(quarters) - count,
      amount == In(amount) - 25*count,
      coins == In(coins) - count
    )
  )

  quarters = quarters - count
  amount = amount - 25*count
  coins = coins - count
}

def takeDimes(count: Z): Unit = {
  Contract(
    Requires(
      count >= 0,
      count <= dimes
    ),
    Modifies(dimes, amount, coins),
    Ensures(
      dimes == In(dimes) - count,
      amount == In(amount) - 10*count,
      coins == In(coins) - count
    )
  )

  dimes = dimes - count
  amount = amount - 10*count
  coins = coins - count
}

def takeNickels(count: Z): Unit = {
  Contract(
    Requires(
      count >= 0,
      count <= nickels
    ),
    Modifies(nickels, amount, coins),
    Ensures(
      nickels == In(nickels) - count,
      amount == In(amount) - 5*count,
      coins == In(coins) - count
    )
  )

  nickels = nickels - count
  amount = amount - 5*count
  coins = coins - count
}

def takePennies(count: Z): Unit = {
  Contract(
    Requires(
      count >= 0,
      count <= pennies
    ),
    Modifies(pennies, amount, coins),
    Ensures(
      pennies == In(pennies) - count,
      amount == In(amount) - count,
      coins == In(coins) - count
    )
  )

  pennies = pennies - count
  amount = amount - count
  coins = coins - count
}

////////// Test code //////////////
assert(quarters == 0 & nickels == 0 & dimes == 0 & nickels == 0 & amount == 0 & coins == 0)

addQuarters(5)
addNickels(3)
addPennies(4)

assert(quarters == 5 & dimes == 0 & nickels == 3 & pennies == 4 & amount == 144 & coins == 12)

takePennies(2)
takeQuarters(5)

assert(quarters == 0 & dimes == 0 & nickels == 3 & pennies == 2 & amount == 17 & coins == 5)

addQuarters(1)
addDimes(1)

assert(quarters == 1 & dimes == 1 & nickels == 3 & pennies == 2 & amount == 52 & coins == 7)

takeNickels(2)
takeDimes(1)

assert(quarters == 1 & dimes == 0 & nickels == 1 & pennies == 2 & amount == 32 & coins == 4)
