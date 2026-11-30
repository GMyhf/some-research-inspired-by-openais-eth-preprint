import Paper7.DNNFExplicitCounterMod
import Paper7.CircuitSparsePrimes

/-! Trial division on the generator's polynomial-in-candidate unary
work tapes. Every possible divisor is tested against the actual
remainder of the candidate, preserving its original value. -/
namespace Paper7.CircuitLanguages.Preparation.PrimeTrial
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt
abbrev layout:=WordSimulation.MultiTape.Placement.Layout.prefix (show 5≤8 by decide)
def bank (j r g t p left bad : ℕ) (out : List Z) : Store Z 8:=
  ⟨![j,r,g,t,0,p,left,bad],out⟩
def clean (j p left bad : ℕ) (out : List Z):=bank j 0 0 0 p left bad out
def kernel : Stmt Z 8:=Placement.rename layout DNNF.Explicit.Counter.modular

theorem filled (j r t p left bad : ℕ) (out : List Z) :
    Placement.fill layout (clean j p left bad out).reg (DNNF.Explicit.Counter.state j r t out)=
      bank j r (j-r) t p left bad out := by
  ext i
  · fin_cases i <;>rfl
  · rfl

def compute : Stmt Z 8:=(copyAdd 0 2 4).seq ((copyAdd 5 3 4).seq kernel)

theorem remainder (j p left bad : ℕ) (out : List Z) (pos : 0<j) :
    ∃c≤7*j+2+(7*p+2+((9*j+8)*p+1)),Does compute (clean j p left bad out) c
      (bank j (p%j) (j-p%j) 0 p left bad out) := by
  let s:=clean j p left bad out
  let a:=bank j 0 j 0 p left bad out
  let b:=bank j 0 j p p left bad out
  have f : Does (copyAdd 0 2 4) s (7*j+2) a:=by
    convert copied s 0 2 4 (by decide) (by decide) (by decide) rfl using 1
    ext i
    · fin_cases i <;> simp [s,a,clean,bank,Store.set,update]
    · rfl
  have g : Does (copyAdd 5 3 4) a (7*p+2) b:=by
    convert copied a 5 3 4 (by decide) (by decide) (by decide) rfl using 1
    ext i
    · fin_cases i <;> simp [a,b,bank,Store.set,update]
    · rfl
  obtain ⟨c,le,path⟩:=DNNF.Explicit.Counter.modular_exact j 0 p out pos
  have placed:=Placement.exact path layout s.reg
  simp only [s,filled,Nat.sub_zero,Nat.zero_add] at placed
  exact ⟨_,Nat.add_le_add_left (Nat.add_le_add_left le _) _,Does.seq f (Does.seq g placed)⟩

def flag : Stmt Z 8 := .cond 1 (.inc 7) .skip
def restore : Stmt Z 8 := (clear 1).seq (clear 2)
def next : Stmt Z 8 := (Stmt.inc 0).seq (.dec 6)
def check : Stmt Z 8 := compute.seq (flag.seq (restore.seq next))

theorem flagged (j r g p left bad : ℕ) (out : List Z) :
    Does flag (bank j r g 0 p left bad out) 2
      (bank j r g 0 p left (bad+(decide (r=0)).toNat) out) := by
  let s:=bank j r g 0 p left bad out
  by_cases h:r=0
  · subst r
    have add : Does (.inc 7) s 1 (s.set 7 (s.reg 7+1)):=Does.inc ..
    have last_ : s.set 7 (s.reg 7+1)=bank j 0 g 0 p left (bad+1) out:=by
      ext i
      · fin_cases i <;> simp [s,bank,Store.set,update]
      · rfl
    rw [last_] at add
    exact Does.yes (show s.reg 1=0 from rfl) add
  · have no : (decide (r=0)).toNat=0:=by simp [h]
    rw [no,Nat.add_zero]
    exact Does.no (show s.reg 1≠0 from h) (Does.skip s)

theorem restored (j r g p left bad : ℕ) (out : List Z) :
    Does restore (bank j r g 0 p left bad out) (2*r+1+(2*g+1)) (clean j p left bad out) := by
  let s:=bank j r g 0 p left bad out
  let a:=s.set 1 0
  have x:=cleared s (1:Fin 8)
  have y:=cleared a (2:Fin 8)
  have last_ : a.set 2 0=clean j p left bad out:=by
    ext i
    · fin_cases i <;> simp [a,s,clean,bank,Store.set,update]
    · rfl
  rw [last_] at y
  exact Does.seq x y

theorem advanced (j p left bad : ℕ) (out : List Z) :
    Does next (clean j p (left+1) bad out) 2 (clean (j+1) p left bad out) := by
  let s:=clean j p (left+1) bad out
  let a:=s.set 0 (j+1)
  have x:=Does.inc s (0:Fin 8)
  have y : Does (.dec 6) a 1 (a.set 6 (a.reg 6-1)):=Does.dec ..
  have last_ : a.set 6 (a.reg 6-1)=clean (j+1) p left bad out := by
    ext i
    · fin_cases i <;> simp [a,s,clean,bank,Store.set,update]
    · rfl
  rw [last_] at y
  exact Does.seq x y

def checking (p : ℕ) := 40*(p+1)^2
theorem checked (j p left bad : ℕ) (out : List Z) (positive : 0<j) (small : j≤p) :
    ∃c≤checking p,Does check (clean j p (left+1) bad out) c
      (clean (j+1) p left (bad+(decide (p%j=0)).toNat) out) := by
  let r:=p%j
  let a:=bad+(decide (r=0)).toNat
  obtain ⟨t,le,f⟩:=remainder j p (left+1) bad out positive
  have g:=flagged j r (j-r) p (left+1) bad out
  have h:=restored j r (j-r) p (left+1) a out
  have i:=advanced j p left a out
  refine ⟨_,?_,Does.seq f (Does.seq g (Does.seq h i))⟩
  have rr : r≤j:=(Nat.mod_lt p positive).le
  have gap : j-r≤j:=Nat.sub_le .. 
  have mul : j*p≤p*p:=Nat.mul_le_mul_right _ small
  unfold checking
  nlinarith only [le,small,rr,gap,mul]

end Paper7.CircuitLanguages.Preparation.PrimeTrial
#print axioms Paper7.CircuitLanguages.Preparation.PrimeTrial.checked
