// #Sireum #Logika

import org.sireum._

//reverse sequence

//update a sequence to be its reverse
//e.g. if seq is (1,2,3) then it will be updated
//to be (3,2,1)
def reverseSeq(seq: ZS): Unit = {
  Contract(
    Modifies(seq),
    Ensures(
      ∀(0 until seq.size)(k => (seq(k) == In(seq)(In(seq).size-1-k)))
    )
  )

  var i: Z = 0
  while (i < seq.size/2) {
    Invariant(
      Modifies(seq, i),
      0 <= i,
      i <= seq.size,
      seq.size == In(seq).size,
      ∀(0 until i)(k => (seq(k) == In(seq)(In(seq).size-1-k))),
      ∀(0 until i)(k => (seq(In(seq).size-1-k) == In(seq)(k))),
      ∀(i until seq.size-i)(k => (seq(k) == In(seq)(k)))
    )

    var temp: Z = seq(i)
    seq(i) = seq(seq.size-i-1)
    seq(seq.size-i-1) = temp
    i = i + 1
  }
}

/////////// Test code /////////////////
var list: ZS = ZS(1,2,3)
reverseSeq(list)

assert(list == ZS(3,2,1))

list = ZS()
reverseSeq(list)
assert(list == ZS())

list = ZS(5)
reverseSeq(list)
assert(list == ZS(5))

list = ZS(5,2)
reverseSeq(list)
assert(list == ZS(2,5))