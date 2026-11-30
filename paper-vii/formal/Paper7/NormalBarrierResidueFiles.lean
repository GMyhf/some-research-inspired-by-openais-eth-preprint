import Paper7.NormalBarrierPrimeFile
import Paper7.NativePublicNumberFiles
import Paper7.WordClassPhysicalLists

/-! Bounded unary remainders and powers modulo a public modulus are
computed on ordinary tapes. No exponentially long integer 2^i is
constructed in the weight preparation. -/
noncomputable section
namespace Paper7.NormalBarrier.Isolation.ResidueFiles
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuotientRecovery
attribute [local irreducible] Prints Computes

theorem remainder {α : Type} {s : α→Word} {x y : α→ℕ}
    (a : Num s x) (b : Num s y) (positive : ∀q,0<y q) : Num s (fun q=>x q%y q) := by
  have div:=NativePublicNumbers.quotient_from s x y positive a b
  have mul:=Capped.totalize (MainUniform.Numbers.mul b.computes div.computes)
  apply ((a.both mul).then_ (difference _ _)).congr
  intro q
  simp only [tally,List.length_replicate]
  exact congrArg tally (show x q%y q=x q-y q*(x q/y q) from Nat.mod_eq_sub_mul_div).symm

structure Power where
  p : ℕ
  positive : 0<p
  exponent : ℕ
def Power.source (a : Power) := pair (tally a.p) (tally a.exponent)
def ticks (a : Power) : List Word:=List.replicate a.exponent []
def state (a : Power) (j : ℕ) : Word:=pair (tally a.p) (tally (2^j%a.p))

theorem step : Computes (FoldFiles.ask ticks state) (FoldFiles.got ticks state) := by
  let s:=FoldFiles.ask ticks state
  have p:Num s (fun z=>z.1.p):=(copy s).second.first
  have old:Num s (fun z=>2^z.2.val%z.1.p):=(copy s).second.second
  have double:=Capped.totalize (MainUniform.Numbers.mul (MainUniform.Numbers.const s 2) old.computes)
  apply (p.both (remainder double p (fun z=>z.1.positive))).computes.congr
  intro z
  change pair (tally z.1.p) (tally (2*(2^z.2.val%z.1.p)%z.1.p))=
    pair (tally z.1.p) (tally (2^(z.2.val+1)%z.1.p))
  rw [pow_succ,Nat.mul_comm (2^z.2.val) 2,Nat.mul_mod_mod]

theorem tick_frames (a : Power) : FoldFiles.frames (ticks a)=List.replicate a.exponent false := by
  change FoldFiles.frames (List.replicate a.exponent [])=List.replicate a.exponent false
  induction a.exponent with
  | zero=>rfl
  | succ n ih=>
      change false::FoldFiles.frames (List.replicate n [])=false::List.replicate n false
      exact congrArg (List.cons false) ih

theorem power : Num Power.source (fun a=>2^a.exponent%a.p) := by
  let s:=Power.source
  have p:Num s Power.p:=(copy s).first
  have count_:Num s Power.exponent:=(copy s).second
  have frames:Prints s (fun a=>FoldFiles.frames (ticks a)):=by
    apply (count_.then_ (substitute _ (fun _=>[false]))).congr
    intro a
    rw [tick_frames,←List.map_eq_flatMap,List.map_const']
    simp only [tally,List.length_replicate]
  have first:=p.both (remainder (constant s (tally 1)) p Power.positive)
  have init:Prints s (FoldFiles.base ticks state):=frames.both first
  have bound (a : Power) (j : ℕ) (_ : j≤(ticks a).length) :
      (state a j).length≤2*((FoldFiles.base ticks state a).length+1)^1 := by
    have small:=Nat.mod_lt (2^j) a.positive
    simp only [state,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,FoldFiles.base,pow_one]
    omega
  have done_:=init.then_ (Capped.totalize (FoldFiles.polynomial ticks state step 2 1 bound))
  apply done_.second.congr
  intro a
  simp only [ticks,List.length_replicate]

end Paper7.NormalBarrier.Isolation.ResidueFiles
#print axioms Paper7.NormalBarrier.Isolation.ResidueFiles.remainder
#print axioms Paper7.NormalBarrier.Isolation.ResidueFiles.power
