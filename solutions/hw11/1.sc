// #Sireum #Logika

import org.sireum._

//update seq so seq(pos) = newVal
//i.e. if seq was ZS(5,1,4,7), pos was 2, and newVal was 100,
//then function changes seq to: ZS(5,1,100,7)
def setPos(seq: ZS, pos: Z, newVal: Z): Unit = {
  Contract(
        Requires(pos < seq.size, pos >= 0),
        Modifies(seq),
        Ensures(
            ∀(0 until seq.size)(k => (pos != k) __>: seq(k) == In(seq)(k)),
            seq(pos) == newVal
        )
  )

  seq(pos) = newVal
}

/////////// Test code ////////////////
var test: ZS = ZS(5,1,4,7)
setPos(test, 2, 100)
println("Updated sequence: ", test)
assert(test == ZS(5,1,100,7))

test = ZS(7,11)
setPos(test, 0, -5)
println("Updated sequence: ", test)
assert(test == ZS(-5,11))

setPos(test, 1, 17)
println("Updated sequence: ", test)
assert(test == ZS(-5,17))