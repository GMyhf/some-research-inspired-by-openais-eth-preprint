import Paper7.NativeValueModeAnchor
import Paper7.NativeValueChoiceLex
import Paper7.NativeValueLeafCursor
import Paper7.CircuitBlocksDeployedReversal

/-! A supplied lexicographic stopping address is compared inside the
ordinary witness machine. The endpoint has one flag and a fixed-width
binary word, including the endpoint just past the final tuple. -/
noncomputable section
namespace Paper7.NativeValueOracle.ModeCut
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitLanguages.Relativized
attribute [local irreducible] Prints Computes
variable {α:Type} (base:α→ModePool.Anchor)
abbrev width (a:α):=ChoiceGrid.N MenuCodec.grid (base a).f
def row (k:α→ℕ) (fit:∀a,k a≤2^width base a) (a:α):LeafCursor.Cursor:=⟨width base a,k a,fit a⟩
def code (k:α→ℕ) (fit:∀a,k a≤2^width base a) (a:α):Files.Word:=(row base k fit a).code
def keep (k:α→ℕ) (u:ModePool.Guesses base):Bool:=decide (FiniteThreshold.number u.2<k u.1)
def entry (k:α→ℕ) (fit:∀a,k a≤2^width base a) (u:ModePool.Guesses base):LeafCursor.Pair:=
  ⟨row base k fit u.1,LeafCursor.rev u.2⟩
theorem reverse_ord {E:ℕ} (x:Fin E→Bool):LeafCursor.ord (LeafCursor.rev x)=FiniteThreshold.number x:=by
  rw [←LeafCursor.ordinal]
  apply congrArg FiniteThreshold.number;funext i;exact congrArg x (Fin.rev_rev i)
theorem membership (k:α→ℕ) (fit:∀a,k a≤2^width base a):
    Prints (ModePool.tupleFile base (code base k fit)) (fun u=>[keep base k u]):=by
  let s:=ModePool.tupleFile base (code base k fit)
  have r:Prints s (fun u=>List.ofFn (LeafCursor.rev u.2)):=by
    apply ((copy s).second.then_ (CircuitBlocks.Boundary.Deployment.reverse_file.reindex (fun u:ModePool.Guesses base=>List.ofFn u.2))).congr
    intro u;exact NativePublicBinary.reverse_ofFn u.2
  have raw:Prints s (fun u=>(entry base k fit u).file):=(copy s).first.second.both r
  apply (raw.then_ (LeafCursor.membership.reindex (entry base k fit))).congr
  intro u;apply congrArg (fun b=>[b]);change decide (LeafCursor.ord (LeafCursor.rev u.2)<k u.1)=_
  rw [reverse_ord];rfl

def stop (p:(a:α)→(base a).f.Pick) (a:α):ℕ:=FiniteThreshold.number (MenuCodec.code (base a).f (p a))
theorem stops (p:(a:α)→(base a).f.Pick) (a:α): stop base p a≤2^width base a:=(FiniteThreshold.number_lt _).le
theorem original_order (p:(a:α)→(base a).f.Pick) (a:α) (q:(base a).f.Pick):
    keep base (stop base p) ⟨a,MenuCodec.code (base a).f q⟩=true ↔
      ChoiceGrid.Earlier (MenuCodec.positions (base a).f q) (MenuCodec.positions (base a).f (p a)):=by
  let f:=(base a).f
  change decide (FiniteThreshold.number (MenuCodec.code f q)<FiniteThreshold.number (MenuCodec.code f (p a)))=true ↔ _
  rw [decide_eq_true_eq,←CompactWords.lex_numeric]
  exact ChoiceGrid.lex MenuCodec.grid f (MenuCodec.positions f q) (MenuCodec.positions f (p a)) (MenuCodec.fits f q) (MenuCodec.fits f (p a))

end Paper7.NativeValueOracle.ModeCut
#print axioms Paper7.NativeValueOracle.ModeCut.membership
#print axioms Paper7.NativeValueOracle.ModeCut.original_order
