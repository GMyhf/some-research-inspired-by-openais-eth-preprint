import Paper7.WilliamsIKWDiagonalTable

noncomputable section
namespace Paper7.WilliamsIKW.Diagonal
open WilliamsTableau NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open MainUniform.SparseLogic CircuitEncoding FiniteThreshold
section
variable {α:Type} {s:α→Word} (f:Word→Word) (reader:Computes (id:Word→Word) f)
variable (n B:α→ℕ) (room:∀x,B x+1≤2^n x)
include reader room
theorem mismatch_file (c:(x:α)→Fin (2^B x)) (i:(x:α)→Fin (2^(B x+1))) (j:(x:α)→Fin (B x+1))
    (ns:N s n) (bs:N s B) (cs:N s (fun x=>(c x).val)) (is_:N s (fun x=>(i x).val)) (js:N s (fun x=>(j x).val)):
    Test s (fun x=>atInput f (n x) (B x) (c x) (j x)≠digits (B x+1) (i x).val (j x)):=by
  have code:=Fields.unary (fun x=>(c x).isLt) bs cs
  have at_:=Fields.unary (fun x=>(j x).isLt.trans_le (room x)) ns js
  have pred:=Evaluator.apply_ (code.then_ (reader.reindex (fun x=>Code.field (B x) (c x).val))) at_
  have total:=plus bs (const s 1)
  have bits_:=Fields.unary (fun x=>(i x).isLt) total is_
  have ans:=FilterRank.bit_ s (fun x=>B x+1) (fun x=>digits (B x+1) (i x).val) j bits_ js
  have eq_:=MeasurementVector.equal_ pred ans
  apply not_;apply eq_.congr;intro x;congr 1;apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,yes,List.cons.injEq,and_true];rfl
set_option maxHeartbeats 270000 in
theorem absent_file (i:(x:α)→Fin (2^(B x+1))) (ns:N s n) (bs:N s B) (cs:N s (fun x=>2^B x))
    (is_:N s (fun x=>(i x).val)):Test s (fun x=>absent f (n x) (B x) (i x)):=by
  let t:=fun x=>2^B x;let top:=key s (n:=t)
  let h:=fun j:Item t=>B j.1+1;let row:=key top (n:=h)
  have outer:Computes top (s∘Sigma.fst):=(copy top).computes.first
  have middle:Computes row (top∘Sigma.fst):=(copy row).computes.first
  have old:Computes row (s∘fun j:Item h=>j.1.1):=middle.then_ (outer.reindex Sigma.fst)
  let get:=fun j:Item h=>j.1.1
  let W:=fun j:Item h=>n (get j);let D:=fun j:Item h=>B (get j)
  have diff:=mismatch_file f reader W D (fun j=>room (get j)) (fun j=>j.1.2) (fun j=>i (get j)) Sigma.snd
    (old.then_ (ns.reindex get)) (old.then_ (bs.reindex get)) (middle.then_ ((copy top).computes.second.reindex Sigma.fst))
    (old.then_ (is_.reindex get)) (copy row).computes.second
  have rowLen:N top h:=plus (outer.then_ (bs.reindex Sigma.fst)) (const top 1)
  let pred:=fun (u:Item t) (j:Fin (h u))=>atInput f (n u.1) (B u.1) u.2 j≠digits (B u.1+1) (i u.1).val j
  have some_:Test top (fun u=>∃j,pred u j):=exists_ (s:=top) rowLen pred diff
  have all_:Test s (fun x=>∀c:Fin (t x),∃j,pred ⟨x,c⟩ j):=all (s:=s) cs (fun x c=>∃j,pred ⟨x,c⟩ j) some_
  exact replace all_ (fun x=>(misses f (n x) (B x) (i x)).symm)
end
def least_ (f:Word→Word) (n B:ℕ) (i:Fin (2^(B+1))):Prop:=
  absent f n B i ∧ ∀k:Fin (2^(B+1)),k.val < i.val → ¬absent f n B k
theorem unique (f:Word→Word) (n B:ℕ) (i:Fin (2^(B+1))):least_ f n B i ↔ i=selected f n B:=by
  classical
  constructor
  · rintro ⟨available,below⟩
    have mem:i∈options f n B:=by simpa [options] using available
    have ge:selected f n B ≤ i:=Finset.min'_le _ _ mem
    exact le_antisymm (le_of_not_gt (fun lt_=>below _ lt_ (first ..).1)) ge
  · rintro rfl;exact first .. 
end Paper7.WilliamsIKW.Diagonal
#print axioms Paper7.WilliamsIKW.Diagonal.absent_file
