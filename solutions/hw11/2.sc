// #Sireum #Logika

import org.sireum._

//update a so each a(pos) = pos
//i.e. ZS(0, 1, 2, ...)
def setToPos(a: ZS): Unit = {
  Contract(
    Modifies(a),
    Ensures(
      ∀(0 until a.size)(k => (a(k) == k))
    )
  )

  var pos: Z = 0
  while (pos < a.size) {
    Invariant(
      Modifies(a, pos),
      0 <= pos,
      pos <= a.size,
      a.size == In(a).size,
      ∀(0 until pos)(k => (a(k) == k)),
      ∀(pos until a.size)(k => (a(k) == In(a)(k)))
    )

    a(pos) = pos
    pos = pos + 1
  }
}

/////////// Test code ////////////////
var test: ZS = ZS(2,4,6,8,10)
setToPos(test)
println("Updated sequence: ", test)
assert(test == ZS(0,1,2,3,4))

test = ZS(7,11)
setToPos(test)
println("Updated sequence: ", test)
assert(test == ZS(0,1))

test = ZS()
setToPos(test)
println("Should be an empty sequence: ", test)
assert(test == ZS())