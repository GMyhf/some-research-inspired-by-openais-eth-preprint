import Paper7.MainUniformTaylorMismatch
import Paper7.MainLayoutTail

/-! The polynomial-time ordinary machine decodes the two word labels of a site,
computes all tensor character entries, and prints precisely the excluded rows. -/
noncomputable section
namespace Paper7.MainUniform.Characters
open MainLayout Scope NativeDfsControl NativeDfsControl.Files Numbers Labels
open scoped BigOperators

abbrev Flag {α:Type} (s:α→Word) (f:α→Prop) [DecidablePred f]:=Computes s (fun x=>[decide (f x)])

theorem and_ {α:Type} {s:α→Word} {p q:α→Prop} [DecidablePred p] [DecidablePred q]
    (a:Flag s p) (b:Flag s q):Flag s (fun x=>p x ∧ q x):=by
  apply (Loops.choose a b (constant s [false]).computes).congr
  intro x;by_cases h:p x <;>simp [h]

theorem physical_bits {α:Type} (s:α→Word) (n:α→ℕ) (f:(x:α)→Fin (n x)→Bool)
    (pos:∀x,0<n x) (count:N s n)
    (item:Computes (fun z:Σx,Fin (n x)=>pair (s z.1) (tally z.2.val)) (fun z=>[f z.1 z.2])):
    Computes s (fun x=>List.ofFn (f x)):=by
  let g:=fun (x:α) (j:ℕ)=>if h:j<n x then f x ⟨j,h⟩ else false
  have at_:Computes (fun z:Σx,Fin (n x)=>pair (s z.1) (tally z.2.val)) (fun z=>[g z.1 z.2.val]):=
    item.congr (fun z=>by simp only [g,dif_pos z.2.isLt])
  apply (((copy s).computes.both count).then_ (Computes.batch s n (fun x j=>[g x j]) pos at_)).congr
  intro x;change (List.range (n x)).flatMap (fun j=>[g x j])=List.ofFn (f x)
  rw [←List.map_eq_flatMap];apply List.ext_getElem
  · simp
  · intro j h _;have lt_:j<n x:=by simpa only [List.length_map,List.length_range] using h
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,g,dif_pos lt_]

section
variable {α:Type} (s:α→Word) (C:α→Scope.Input) (raw:Computes s (fun x=>(C x).file))
variable (u:(x:α)→Walk.L (C x).toSource) (ux:N s (fun x=>((C x).code (u x)).val))
include raw ux

theorem digits (j:(x:α)→Fin (C x).Q) (time:N s (fun x=>(j x).val)):
    N s (fun x=>((u x (j x)).1).val) ∧ N s (fun x=>((u x (j x)).2).val):=by
  obtain ⟨l,r⟩:=Walk.words_ s C raw u ux
  exact ⟨(Input.digit_ s C raw j (fun x=>Walk.left (C x).toSource (u x)) time l).congr
    (fun x=>congrArg (fun i:Fin (C x).r=>tally i.val) (Walk.left_digit _ _ _)),
    (Input.digit_ s C raw j (fun x=>Walk.right (C x).toSource (u x)) time r).congr
    (fun x=>congrArg (fun i:Fin (C x).r=>tally i.val) (Walk.right_digit _ _ _))⟩

theorem negative:N s (fun x=>(negativeSites (u x)).card):=by
  let row:=fun z:Σx,Fin (C x).Q=>pair (s z.1) (tally z.2.val)
  have old:Computes row (s∘Sigma.fst):=(copy row).computes.first
  obtain ⟨l,r⟩:=digits row (C∘Sigma.fst) (old.then_ (raw.reindex Sigma.fst)) (fun z=>u z.1) (old.then_ (ux.reindex Sigma.fst)) Sigma.snd (copy row).computes.second
  let val:=fun (x:α) (j:Fin (C x).Q)=>if (u x j).2<(u x j).1 then 1 else 0
  have counts:N row (fun z=>val z.1 z.2):=(chooseN (lt_ r l) (const row 1) (const row 0)).congr (fun z=>by simp only [decide_eq_true_eq];rfl)
  apply (sumFin s _ val (fun x=>(C x).nodes) (Input.arg s C raw 3) counts).congr
  intro x;simp only [val,Finset.sum_boole,Nat.cast_id,negativeSites]

theorem outside_ (lo k:α→ℕ) (lower:N s lo) (width:N s k):Flag s (fun x=>bad (lo x) (k x) (u x)):=by
  have a:=negative s C raw u ux
  apply (Loops.choose (lt_ a lower) (constant s [true]).computes (lt_ (plus lower width) a)).congr
  intro x;simp only [decide_eq_true_eq,bad]
  by_cases h:(negativeSites (u x)).card<lo x
  · simp [h,Nat.not_le_of_gt h]
  · simp [h,Nat.le_of_not_gt h]

theorem atom_ (v:(x:α)→Walk.L (C x).toSource) (vx:N s (fun x=>((C x).code (v x)).val))
    (j:(x:α)→Fin (C x).Q) (at_:N s (fun x=>(j x).val)) (w:α→ℕ) (alive:∀x,0<w x) (width:N s w):
    Words.Out s w (fun x=>(atom (u x (j x)) (v x (j x)):ℤ)):=by
  obtain ⟨ul,ur⟩:=digits s C raw u ux j at_
  obtain ⟨vl,vr⟩:=digits s C raw v vx j at_
  have eq_:Flag s (fun x=>v x (j x)=u x (j x)):=by
    apply (and_ (equals vl ul) (equals vr ur)).congr
    intro x;simp only [Fin.val_inj,Prod.ext_iff]
  have sw:Flag s (fun x=>v x (j x)=(u x (j x)).swap):=by
    apply (and_ (equals vl ur) (equals vr ul)).congr
    intro x;simp only [Fin.val_inj,Prod.ext_iff,Prod.fst_swap,Prod.snd_swap]
  have zero:=Taylor.zero_ s w width;have one:=Taylor.one_ s w alive width
  have neg:=Words.arithmetic s w _ _ .sub zero one
  have signed:=Taylor.select s w _ _ _ (lt_ ur ul) neg one
  apply (Taylor.select s w _ _ _ eq_ one (Taylor.select s w _ _ _ sw signed zero)).congr
  intro x;dsimp only [Words.operation];simp only [decide_eq_true_eq,zero_sub,atom,sign];rfl

theorem character_ (v:(x:α)→Walk.L (C x).toSource) (vx:N s (fun x=>((C x).code (v x)).val))
    (w:α→ℕ) (alive:∀x,0<w x) (width:N s w):Words.Out s w (fun x=>(character (u x) (v x):ℤ)):=by
  let row:=fun z:Σx,Fin (C x).Q=>pair (s z.1) (tally z.2.val)
  have old:Computes row (s∘Sigma.fst):=(copy row).computes.first
  have entries:=atom_ row (C∘Sigma.fst) (old.then_ (raw.reindex Sigma.fst)) (fun z=>u z.1) (old.then_ (ux.reindex Sigma.fst))
    (fun z=>v z.1) (old.then_ (vx.reindex Sigma.fst)) Sigma.snd (copy row).computes.second (w∘Sigma.fst) (fun z=>alive z.1) (old.then_ (width.reindex Sigma.fst))
  exact Words.Fold.apply_ s w (fun x=>(C x).Q) (fun x j=>atom (u x j) (v x j)) true alive (fun x=>(C x).nodes) width (Input.arg s C raw 3) entries
end

def excluded (c:Scope.Source) (lo k:ℕ) (i:Fin c.Size):Bool:=decide (bad lo k (c.code.symm i))

theorem bad_mask {α:Type} (s:α→Word) (C:α→Scope.Input) (lo k:α→ℕ) (raw:Computes s (fun x=>(C x).file))
    (base_:N s lo) (span:N s k):Computes s (fun x=>List.ofFn (excluded (C x).toSource (lo x) (k x))):=by
  let row:=fun z:Σx,Fin (C x).Size=>pair (s z.1) (tally z.2.val)
  have old:Computes row (s∘Sigma.fst):=(copy row).computes.first
  have addr:N row (fun z=>((C z.1).code ((C z.1).code.symm z.2)).val):=(copy row).computes.second.congr (fun z=>by simp only [Equiv.apply_symm_apply])
  have flags:=outside_ row (C∘Sigma.fst) (old.then_ (raw.reindex Sigma.fst)) (fun z=>(C z.1).code.symm z.2) addr
    (lo∘Sigma.fst) (k∘Sigma.fst) (old.then_ (base_.reindex Sigma.fst)) (old.then_ (span.reindex Sigma.fst))
  exact physical_bits s (fun x=>(C x).Size) _ (fun x=>Nat.mul_pos (C x).db.positive (C x).db.positive) (Walk.size_ s C raw) flags
end Paper7.MainUniform.Characters
#print axioms Paper7.MainUniform.Characters.character_
#print axioms Paper7.MainUniform.Characters.bad_mask
