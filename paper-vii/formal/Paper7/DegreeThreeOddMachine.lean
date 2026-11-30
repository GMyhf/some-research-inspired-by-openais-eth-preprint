import Paper7.DegreeThreeOddCount
import Paper7.NativeValueCNFRootVerify
import Paper7.NativeValueVerifierZero

/-! A real ordinary polynomial verifier for the two-branch oddifier.
It reads the active bit, extracts the old witness, runs the original
clocked machine, or checks that every supplied witness bit is zero. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.OddVerifier
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open ReductionLanguages NativeValueOracle MainUniform.Numbers NativeDfsLeaf
open scoped Classical

def width (c d:ℕ) (x:Input):ℕ:=c*(x.1+1)^d
def total (c d:ℕ) (x:Input):ℕ:=width c d x+2

theorem width_file (c d:ℕ):Prints Fields.bits (fun x=>tally (width c d x)):=by
  have n:N Fields.bits (fun x:Input=>x.1):=
    (copy Fields.bits).length_.computes.congr (fun x=>congrArg tally List.length_ofFn)
  exact Capped.totalize (mul (const Fields.bits c) (timesPower d (plus n (const Fields.bits 1))))

theorem total_file (c d:ℕ):Prints Fields.bits (fun x=>tally (total c d x)):=
  Capped.totalize (plus (width_file c d).computes (const Fields.bits 2))

abbrev Case (c d:ℕ):=Padding.Var (total c d)
def source {c d:ℕ} (p:Case c d):Word:=pair (Fields.bits p.1) (List.ofFn p.2)
def request {c d:ℕ} (p:Case c d):Input:=ReductionLanguages.pair p.1 (old p.2)

theorem separated (c d:ℕ):Prints (source (c:=c) (d:=d))
    (fun p=>pair (List.ofFn (old p.2)) [active p.2,free p.2]):=by
  let src:=source (c:=c) (d:=d)
  let data:=fun p:Case c d=>List.ofFn (old p.2)
  let tail_:=fun p:Case c d=>[active p.2,free p.2]
  have count_:Prints src (fun p=>tally (width c d p.1)):=
    (copy src).first.then_ ((width_file c d).reindex Sigma.fst)
  have word:Prints src (fun p=>data p++tail_ p):=
    (copy src).second.congr (fun p=>words p.2)
  exact (count_.both word).then_ (splitAt_ data tail_ (fun p=>tally (width c d p.1))
    (fun _=>by simp only [tally,List.length_replicate,data,List.length_ofFn]))

theorem request_file (c d:ℕ):Prints (source (c:=c) (d:=d)) (Fields.bits∘request):=by
  apply ((copy source).first.both (separated c d).first).congr
  intro p
  exact (ShortWitness.original_pair p.1 (old p.2)).symm

theorem active_file (c d:ℕ):Prints (source (c:=c) (d:=d)) (fun p=>[active p.2]):=by
  let src:=source (c:=c) (d:=d)
  have index:Prints src (fun p=>tally (width c d p.1)):=
    (copy src).first.then_ ((width_file c d).reindex Sigma.fst)
  exact ProbeRow.bitAt src (fun p=>total c d p.1) (fun p=>p.2)
    (fun p=>Fin.natAdd (width c d p.1) (0:Fin 2)) (copy src).second index

def result (V:Verifier) {c d:ℕ} (p:Case c d):Bool:=
  accept (fun y=>GlobalParityClockedVerifier.timed V.decider V.coefficient V.degree
    (ReductionLanguages.pair p.1 y)) p.2

theorem original (V:Verifier) (c d:ℕ):Prints (source (c:=c) (d:=d)) (fun p=>[result V p]):=by
  have oldTest:Prints source (fun p:Case c d=>
      [GlobalParityClockedVerifier.timed V.decider V.coefficient V.degree (request p)]):=
    (request_file c d).then_ ((GlobalParityClockedVerifier.simulated V.decider V.coefficient V.degree).reindex request)
  have zeroTest:Prints source (fun p:Case c d=>[Padding.clean (List.ofFn p.2)]):=
    (copy source).second.then_ (Padding.clean_file (fun p:Case c d=>List.ofFn p.2))
  apply (MaskFile.choose (active_file c d) oldTest zeroTest).congr
  intro p
  unfold result accept
  cases active p.2 <;>rfl

theorem old_count (V:Verifier) (c d:ℕ) (x:Input):
    Nat.card {y:Fin (width c d x)→Bool//
      GlobalParityClockedVerifier.timed V.decider V.coefficient V.degree (ReductionLanguages.pair x y)=true}=
        ReductionLanguages.paths V c d x:=by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun y=>CNFRoot.original_clock V (ReductionLanguages.pair x y))

theorem sharp (V:Verifier) (c d:ℕ):
    ∃F:Input→ℕ,SharpP F ∧ ∀x,F x=2*ReductionLanguages.paths V c d x+1:=by
  obtain ⟨F,hF,correct⟩:=Padding.ordinary Fields.bits (total c d) (total_file c d)
    (result V) (original V c d)
  refine ⟨F,hF,?_⟩
  intro x
  have eq:=correct x
  rw [Fields.word_bits] at eq
  exact eq.trans ((counted (fun y:Fin (width c d x)→Bool=>
    GlobalParityClockedVerifier.timed V.decider V.coefficient V.degree (ReductionLanguages.pair x y))).trans
      (congrArg (fun n=>2*n+1) (old_count V c d x)))

theorem closure {f:Input→ℕ} (hf:SharpP f):SharpP (fun x=>2*f x+1):=by
  obtain ⟨V,c,d,hf⟩:=hf
  obtain ⟨F,hF,exact_⟩:=sharp V c d
  have eq:F=(fun x=>2*f x+1):=funext (fun x=>(exact_ x).trans (congrArg (fun n=>2*n+1) (hf x).symm))
  exact eq ▸ hF

end Paper7.DegreeThreeHamiltonian.OddVerifier
#print axioms Paper7.DegreeThreeHamiltonian.OddVerifier.original
#print axioms Paper7.DegreeThreeHamiltonian.OddVerifier.closure
