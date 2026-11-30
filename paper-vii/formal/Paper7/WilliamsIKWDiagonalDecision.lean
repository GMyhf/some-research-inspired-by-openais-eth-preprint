import Paper7.WilliamsIKWDiagonalFile

noncomputable section
namespace Paper7.WilliamsIKW.Diagonal
open WilliamsTableau NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open MainUniform.SparseLogic CircuitEncoding FiniteThreshold
theorem least_file {α:Type} {s:α→Word} (f:Word→Word) (reader:Computes (id:Word→Word) f)
    (n B:α→ℕ) (room:∀x,B x+1≤2^n x) (i:(x:α)→Fin (2^(B x+1))) (ns:N s n) (bs:N s B)
    (cs:N s (fun x=>2^B x)) (ts:N s (fun x=>2^(B x+1))) (ix:N s (fun x=>(i x).val)):
    Test s (fun x=>least_ f (n x) (B x) (i x)):=by
  let T:=fun x=>2^(B x+1);let top:=key s (n:=T)
  have src:Computes top (s∘Sigma.fst):=(copy top).computes.first
  have j:N top (fun z:Item T=>z.2.val):=(copy top).computes.second
  have early:=below j (src.then_ (ix.reindex Sigma.fst))
  have earlier:=absent_file f reader (n∘Sigma.fst) (B∘Sigma.fst) (fun z:Item T=>room z.1) Sigma.snd
    (src.then_ (ns.reindex Sigma.fst)) (src.then_ (bs.reindex Sigma.fst)) (src.then_ (cs.reindex Sigma.fst)) j
  exact and_ (absent_file f reader n B room i ns bs cs ix) (everyRow ts (imp early (not_ earlier)))
def flag (f:Word→Word) (n B:ℕ) (w:Word):Prop:=∃i,least_ f n B i ∧ ∃j:Fin (B+1),
    Code.field n j.val=w ∧ digits (B+1) i.val j=true
theorem at_field (f:Word→Word) (n B:ℕ) (room:B+1≤2^n) (j:Fin (B+1)):
    flag f n B (Code.field n j.val)↔digits (B+1) (selected f n B).val j=true:=by
  constructor
  · rintro ⟨i,low,k,eq_,b⟩;rw [(unique ..).mp low] at b
    have equal:k=j:=Fin.ext ((Fields.field_inj n (k.isLt.trans_le room) (j.isLt.trans_le room)).mp eq_)
    exact equal ▸ b
  · intro b;exact ⟨selected f n B,first ..,j,rfl,b⟩
theorem flag_file {α:Type} {s:α→Word} (f:Word→Word) (reader:Computes (id:Word→Word) f)
    (n B:α→ℕ) (room:∀x,B x+1≤2^n x) (w:α→Word) (ns:N s n) (bs:N s B)
    (cs:N s (fun x=>2^B x)) (ts:N s (fun x=>2^(B x+1))) (inp:Computes s w):
    Test s (fun x=>flag f (n x) (B x) (w x)):=by
  let T:=fun x=>2^(B x+1);let top:=key s (n:=T)
  have src:Computes top (s∘Sigma.fst):=(copy top).computes.first
  have i:N top (fun z:Item T=>z.2.val):=(copy top).computes.second
  have small:=least_file f reader (n∘Sigma.fst) (B∘Sigma.fst) (fun z:Item T=>room z.1) Sigma.snd
    (src.then_ (ns.reindex Sigma.fst)) (src.then_ (bs.reindex Sigma.fst)) (src.then_ (cs.reindex Sigma.fst)) (src.then_ (ts.reindex Sigma.fst)) i
  let t:=fun z:Item T=>B z.1+1;let row:=key top (n:=t)
  let get:=fun z:Item t=>z.1.1
  have old:Computes row (top∘Sigma.fst):=(copy row).computes.first
  have root:Computes row (s∘get):=old.then_ (src.reindex Sigma.fst)
  have j:N row (fun z:Item t=>z.2.val):=(copy row).computes.second
  have address:=Fields.unary (fun z:Item t=>z.2.isLt.trans_le (room (get z))) (root.then_ (ns.reindex get)) j
  have same:Test row (fun z=>Code.field (n (get z)) z.2.val=w (get z)):=(MeasurementVector.equal_ address (root.then_ (inp.reindex get))).congr (fun _=>by simp only [SparseLogic.same,Function.comp_apply])
  have total:N top t:=plus (src.then_ (bs.reindex Sigma.fst)) (const top 1)
  have table_:=Fields.unary (fun z:Item T=>z.2.isLt) total i
  have data_:=FilterRank.bit_ row (t∘Sigma.fst) (fun z=>digits (t z.1) z.1.2.val) Sigma.snd (old.then_ (table_.reindex Sigma.fst)) j
  exact someRow ts (and_ small (someRow total (and_ same (Fixed.boolTest data_))))
theorem width_file {α:Type} {s:α→Word} {n:α→ℕ} (d:ℕ) (v:N s n):N s (fun x=>width d (n x)):=by
  have g:=timesPower d (plus v (const s 1));have c:=plus (plus v g) (const s 3)
  exact plus (mul (const s 2) (plus (plus v (const s 1))
    (plus (plus (mul g (plus (const s 6) (mul (const s 2) c))) (mul (const s 4) c)) (const s 1)))) (const s 1)
end Paper7.WilliamsIKW.Diagonal
#print axioms Paper7.WilliamsIKW.Diagonal.flag_file
#print axioms Paper7.WilliamsIKW.Diagonal.at_field
