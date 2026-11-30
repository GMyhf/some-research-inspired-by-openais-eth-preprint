import Paper7.QuadraticVerifierPhysicalGateCapture
import Mathlib.Data.List.FinRange

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open CircuitEncoding SelectedIndex

theorem all_fields (B n : ℕ) (f : ℕ→ℕ):fields B f n=(List.range n).flatMap (fun i=>Code.field B (f i)):=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [fields,ih,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem sorted_fields (B : ℕ) (c : Fin g→Bool):
    fields B (name c) (SelectedIndex.count c)=((List.finRange g).filter c).flatMap (fun i=>Code.field B i.val):=by
  let L:=(List.finRange g).filter c
  have nod:L.Nodup:=(List.nodup_finRange g).filter _
  have set_:L.toFinset=SelectedIndex.chosen c:=by ext i;simp [L,SelectedIndex.chosen]
  have sort_:(SelectedIndex.chosen c).sort (· ≤ ·)=L:=by
    rw [←set_];exact (List.toFinset_sort (r:=fun i j : Fin g=>i≤j) nod).mpr ((List.pairwise_le_finRange g).filter _)
  have source:((List.finRange (SelectedIndex.count c)).map ((SelectedIndex.chosen c).orderEmbOfFin rfl))=L:=(Finset.listMap_orderEmbOfFin_finRange _ _).trans sort_
  change fields B (name c) (SelectedIndex.count c)=L.flatMap _
  rw [all_fields,←List.map_coe_finRange,←source]
  simp only [List.flatMap_map];apply List.flatMap_congr;intro i _;rw [actualName];rfl

def fbit (c : Fin g→Bool) (j : ℕ):Bool:=if h:j<g then c ⟨j,h⟩ else false
theorem selections (B : ℕ) (c : Fin g→Bool):
    ((List.range g).flatMap (fun i=>if fbit c i then Code.field B i else []))=fields B (name c) (SelectedIndex.count c):=by
  rw [sorted_fields,←List.map_coe_finRange,List.flatMap_map]
  have local_ (ls : List (Fin g)):(ls.flatMap (fun i=>if fbit c i.val then Code.field B i.val else []))=(ls.filter c).flatMap (fun i=>Code.field B i.val):=by
    induction ls with
    | nil=>rfl
    | cons a l ih=>
      have ha:fbit c a.val=c a:=dif_pos a.isLt
      cases h:c a <;>simp only [List.flatMap_cons,List.filter_cons,ha,h,Bool.false_eq_true,if_false,if_true,List.nil_append,ih]
  exact local_ _

theorem emit_word (f : ℕ→Option Bool) (xs : List Bool) (h:∀i<xs.length,f i=some (byte xs i)):
    (List.range xs.length).filterMap f=xs:=by
  rw [←List.map_coe_finRange,List.filterMap_map]
  have set_:(f ∘ Fin.val)=(some ∘ xs.get):=by
    funext i;rw [Function.comp_apply,h _ i.isLt];simp [byte]
  rw [set_,List.filterMap_eq_map,List.finRange_map_get]

theorem emit_prefix (f : ℕ→Option Bool) (N : ℕ) (xs : List Bool) (len:xs.length≤N)
    (active:∀i<xs.length,f i=some (byte xs i)) (rest:∀i,xs.length≤ i→i<N→f i=none):
    (List.range N).filterMap f=xs:=by
  have sep:N=xs.length+(N-xs.length):=by omega
  conv_lhs=>rw [sep,List.range_add,List.filterMap_append,emit_word f xs active,List.filterMap_map]
  rw [show (List.range (N-xs.length)).filterMap (f ∘ (xs.length+·))=[] from
    List.filterMap_eq_nil_iff.mpr (fun i hi=>rest (xs.length+i) (by omega) (by have:=List.mem_range.mp hi;omega)),List.append_nil]

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.emit_prefix

