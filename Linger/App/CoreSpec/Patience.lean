module

public import Os.CoreSpec

public section

namespace Linger.App.Patience

@[expose]
def summaryMs : Nat := Os.hangMs

@[expose]
def startWaitMs : Nat := 30000

@[expose]
def socketWaitCapMs : Nat := 30000

@[expose]
def takenWaitMs : Nat := 30000

@[expose]
def heldNameMs : Nat := 30000

@[expose]
def upgradeWaitMs : Nat := 30000

@[expose]
def remoteWaitMs : Nat := 300000

@[expose]
def noticeMs : Nat := 30000

@[expose]
def lagMs : Nat := 240000

end Linger.App.Patience
