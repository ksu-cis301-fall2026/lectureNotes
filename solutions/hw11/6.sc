// #Sireum #Logika

import org.sireum._

var fanOn: B = false
var rotateOn: B = false
var curSpeed: Z = 0

@spec def inv = Invariant(
  curSpeed >= 0,
  curSpeed <= 5,
  fanOn == true __>: curSpeed > 0,
  fanOn == false __>: curSpeed == 0,
  rotateOn == true __>: curSpeed >= 3
)

def setSpeed(speed: Z): Unit = {
  Contract(
    Requires(
      speed >= 0,
      speed <= 5,
      speed == In(curSpeed) - 1 | speed == In(curSpeed) + 1,
      (speed != 2 | In(curSpeed) != 3) | rotateOn == F
    ),
    Modifies(curSpeed, fanOn),
    Ensures(
      curSpeed == speed
    )
  )

  curSpeed = speed
  if (curSpeed == 0) {
    fanOn = false
  } else {
    fanOn = true
  }
}

def turnOn(): Unit = {
  Contract(
    Requires(fanOn == F),
    Modifies(curSpeed, fanOn),
    Ensures(
      fanOn == T,
      curSpeed == 1
    )
  )

  curSpeed = 1
  fanOn = true
}

def turnOff(): Unit = {
  Contract(
    Requires(
      fanOn == T,
      In(curSpeed) == 1
    ),
    Modifies(curSpeed, fanOn),
    Ensures(
      fanOn == F,
      curSpeed == 0
    )
  )

  curSpeed = 0
  fanOn = false
}

def makeRotate(): Unit = {
  Contract(
    Requires(
      curSpeed >= 3,
      rotateOn == F
    ),
    Modifies(rotateOn),
    Ensures(
      rotateOn == T
    )
  )

  rotateOn = true
}

def stopRotate(): Unit = {
  Contract(
    Requires( rotateOn == T ),
    Modifies(rotateOn),
    Ensures( rotateOn == F )
  )

  rotateOn = false
}

////////////////// Test code ////////////////

assert(!fanOn)
assert(curSpeed == 0)
assert(!rotateOn)

turnOn()

assert(fanOn)
assert(curSpeed == 1)

setSpeed(2)
assert(curSpeed == 2)

//The line below should NOT be verified, as we can't turn off a fan with speed 2
//comment it out to skip it
//turnOff()

setSpeed(1)
turnOff()
assert(!fanOn)
assert(curSpeed == 0)

turnOn()
assert(fanOn)
assert(curSpeed == 1)

setSpeed(0)
assert(!fanOn)
assert(curSpeed == 0)

//The line below should NOT be verified, as we can't make an off fan have speed 2
//comment it out to skip it
//setSpeed(2)

setSpeed(1)
assert(fanOn)
assert(curSpeed == 1)

//The line below should NOT be verified, as we can't jump from speed 1 to 3
//comment it out to skip it
//setSpeed(3)

setSpeed(2)
assert(curSpeed == 2)

setSpeed(1)
assert(curSpeed == 1)

//The line below should NOT be verified, as we can't make a fan rotate at speed 1
//comment it out to skip it
//makeRotate()

setSpeed(2)
assert(!rotateOn)

//The line below should NOT be verified, as we can't make a fan rotate at speed 2
//comment it out to skip it
//makeRotate()

setSpeed(3)
makeRotate()
assert(curSpeed == 3)
assert(rotateOn)

//The line below should NOT be verified, as we can't make a rotating fan have speed 2
//comment it out to skip it
//setSpeed(2)

stopRotate()
assert(!rotateOn)
assert(curSpeed == 3)
