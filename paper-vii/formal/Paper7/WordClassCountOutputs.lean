import Paper7.WordClassAdviceCircuits
import Paper7.WordClassSharp
import Paper7.NativeValueSpaceRoot

noncomputable section
namespace Paper7.WordClass.Advice
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding.Code
open Physical
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

def digits (w x:ℕ):Fin w→Bool:=fun j=>x.testBit j.val

theorem read_digits (w x j:ℕ) (fit:x<2^w):
    (List.ofFn (digits w x))[j]?.getD false=x.testBit j:=by
  by_cases h:j<w
  · have p:j<(List.ofFn (digits w x)).length:=by simpa only [List.length_ofFn] using h
    simp only [List.getElem?_eq_getElem p,Option.getD_some,List.getElem_ofFn,digits]
  · have le:(List.ofFn (digits w x)).length≤j:=by simp only [List.length_ofFn];omega
    rw [List.getElem?_eq_none le,Option.getD_none,Nat.testBit_lt_two_pow (fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem padded {s:α→W} (w v:α→ℕ) (wide:Num s w) (printed:Prints s (fun a=>Fields.natField (v a))):
    Prints s (fun a=>List.ofFn (digits (w a) (v a))):=by
  let k:=fun a=>Fields.width (v a)
  have pair_:Prints s (fun a=>Files.pair (field (k a) (v a)) []) := printed.congr (by
    intro a
    simp only [Fields.natField,Files.pair,Relativized.Counter.Tagged.pairWord,field_length,List.append_nil,k])
  have back:=pair_.first.then_ (CircuitBlocks.Boundary.Deployment.reverse_file.reindex (fun a=>field (k a) (v a)))
  have raw:Prints s (fun a=>List.ofFn (digits (k a) (v a))):=back.congr (by
    intro a
    rw [Function.comp_apply,PermissionExposedParameterField.field_reverse _ _ (Fields.width_pos _),List.reverse_reverse,NativeBinary.low_digits]
    rfl)
  let src:=indexed s w
  have data:Prints src (fun p=>List.ofFn (digits (k p.1) (v p.1))):=(copy src).first.then_ (raw.reindex Sigma.fst)
  have bit_:=at_bit data (copy src).second
  exact vector s w (fun a=>digits (w a) (v a)) wide (bit_.congr (fun p=>congrArg (fun b=>[b]) (read_digits _ _ _ (Fields.width_pos _))))

theorem canonical {α:Type} (w v:α→ℕ) (pos:∀a,0<w a) (fit:∀a,v a<2^w a):
    Prints (fun a=>List.ofFn (digits (w a) (v a))) (fun a=>Fields.natField (v a)):=by
  let f:=fun a=>List.ofFn (digits (w a) (v a))
  have big:Prints f (fun a=>field (w a) (v a)):=(CircuitBlocks.Boundary.Deployment.reverse_file.reindex f).congr (by
    intro a
    rw [PermissionExposedParameterField.field_reverse _ _ (fit a),NativeBinary.low_digits]
    rfl)
  exact big.then_ (SpaceCount.canonical w v pos fit)

def countWidth (n:ℕ):=n+1
def countBits (p:CNFPad.Job):Fin (countWidth (CNFRoot.source p).length)→Bool:=
  digits _ (FixedDensity.num p.F)

theorem count_fits (p:CNFPad.Job):FixedDensity.num p.F<2^countWidth (CNFRoot.source p).length:=by
  have a:=FixedDensity.range_ p.F
  apply a.trans_lt
  apply Nat.pow_lt_pow_right (by decide)
  simp only [countWidth,CNFRoot.source,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
  omega

theorem ordinary_output :
    OutputCircuits CNFRoot.source countWidth countBits ↔ counts_in_FPadvice:=by
  have sizes:PolyBound countWidth:=PolyBound.identity.add (PolyBound.constant 1)
  rw [←sharp_equivalence,circuit_advice sizes countBits]
  constructor
  · intro h
    exact post h (canonical _ (fun p:CNFPad.Job=>FixedDensity.num p.F) (fun _=>Nat.succ_pos _) count_fits)
  · rintro ⟨ad,small,printed⟩
    let s:=fun p=>Files.pair (CNFRoot.source p) (ad (CNFRoot.source p).length)
    have wide:Num s (fun p=>countWidth (CNFRoot.source p).length):=(copy s).first.length_.successor
    exact ⟨ad,small,padded _ _ wide printed⟩

end Paper7.WordClass.Advice
#print axioms Paper7.WordClass.Advice.ordinary_output
