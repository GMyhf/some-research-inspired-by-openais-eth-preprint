import Paper7.WilliamsIKWDiagonalDecision
import Paper7.WilliamsIKWExponentialFile

noncomputable section
namespace Paper7.WilliamsIKW.Diagonal
open WilliamsHierarchy WilliamsTableau WilliamsCertificate NativeDfsControl NativeDfsControl.Files
open MainUniform MainUniform.Numbers MainUniform.SparseLogic CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding Filter
def page (d:ℕ) (w:Word):Word:=Files.pair (tally (2^(width d w.length+1))) w
abbrev Sized (d:ℕ):={w:Word//width d w.length+1≤2^w.length}
theorem make (d:ℕ):WorkTape.Priced (fun w:Word=>w.length+2^(width d w.length+1)) (id:Word→Word) (page d):=
  WorkTape.preserve (WorkTape.exponential (id:Word→Word) (fun w=>width d w.length+1)
    (plus (width_file d (copy id).length_.computes) (const id 1))) (fun _=>Nat.le_add_right ..)
theorem checker (d:ℕ) (f:Word→Word) (read:Computes (id:Word→Word) f):
    ∃V:ReductionLanguages.Verifier,∀u:Sized d,Accepts V.decider (CircuitLanguages.Fields.word (page d u.val))↔
      flag f u.val.length (width d u.val.length) u.val:=by
  let s:=page d∘(Subtype.val:Sized d→Word)
  let n:=fun u:Sized d=>u.val.length;let B:=fun u:Sized d=>width d (n u)
  have raw:Computes s (Subtype.val:Sized d→Word):=(copy s).computes.second
  have size_:N s n:=(NativeValueOracle.Capped.totalize raw).length_.computes
  have full:N s (fun u=>2^(B u+1)):=(copy s).computes.first
  have half_:N s (fun u=>2^B u):=by
    apply (quot full (const s 2) (fun _=>by decide)).congr
    intro u;apply congrArg tally;dsimp only;rw [pow_succ,Nat.mul_div_cancel _ (by decide:0<2)]
  have test:=flag_file f read n B Subtype.property Subtype.val size_ (width_file d size_) half_ full raw
  obtain ⟨V,h⟩:=WilliamsTableau.verifier_of_file (NativeValueOracle.Capped.totalize test)
  exact ⟨V,fun u=>(h u).trans yes⟩
theorem diagonal (d:ℕ):∃L:Language,EXP L ∧ ∀ᶠn:ℕ in atTop,∀C:Circuit (Fin n),
    circuitAt L n C→(n+1)^d<C.gates:=by
  obtain ⟨f,read,parse⟩:=read_guess;obtain ⟨V,law⟩:=checker d f read
  let L:=fun x:Input=>Accepts V.decider (CircuitLanguages.Fields.word (page d (CircuitLanguages.Fields.bits x)))
  have poly:PolyBound (fun t=>width d t+1):=by
    unfold width bytes limit;repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  refine ⟨L,exp_after poly (page d) (make d) V,?_⟩
  filter_upwards [enough d] with n room;intro C right;by_contra! easy
  let B:=width d n;obtain ⟨c,code_⟩:=represented f parse n d C easy
  obtain ⟨j,ne⟩:=(misses f n B (selected f n B)).mp (first ..).1 c
  apply ne;rw [code_];apply Bool.eq_iff_iff.mpr
  let y:=FiniteThreshold.digits n j.val;let w:=Code.field n j.val
  have len:w.length=n:=Code.field_length .. 
  let u:Sized d:=⟨w,by simpa only [len] using room⟩
  have check:=law u
  change Accepts V.decider (CircuitLanguages.Fields.word (page d w))↔flag f w.length (width d w.length) w at check
  rw [len] at check
  exact (right y).trans (check.trans (at_field f n B room j))
end Paper7.WilliamsIKW.Diagonal
#print axioms Paper7.WilliamsIKW.Diagonal.diagonal
