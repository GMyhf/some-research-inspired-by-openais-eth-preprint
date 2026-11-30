import Paper7.MainUniformFixedDensity

/-! Finite relations on actual ordinary tapes. Bounded quantifiers traverse
the declared index set, including when it is empty. -/
noncomputable section
namespace Paper7.MainUniform.SparseLogic
open NativeDfsControl NativeDfsControl.Files Numbers Labels SumDispatch
open scoped BigOperators
def truth (p:Prop):Bool:=@decide p (Classical.propDecidable p)
@[simp] theorem yes {p:Prop}:truth p=true↔p:=by simp [truth]
theorem same (p:Prop) [Decidable p]:decide p=truth p:=by by_cases h:p <;>simp [truth,h]
abbrev Test {α:Type} (s:α→Word) (p:α→Prop):=Computes s (fun x=>[truth (p x)])
variable {α β:Type} {s:α→Word} {t:β→Word}
theorem replace {p q:α→Prop} (u:Test s p) (eq_:∀x,p x↔q x):Test s q:=
  u.congr (fun x=>by rw [propext (eq_ x)])
theorem natural {f g:α→ℕ} (e:N s f) (h:N s g):Test s (fun x=>f x=g x):=(equals e h).congr (fun x=>by simp only [same])
theorem below {f g:α→ℕ} (e:N s f) (h:N s g):Test s (fun x=>f x<g x):=(lt_ e h).congr (fun x=>by simp only [same])
theorem not_ {p:α→Prop} (u:Test s p):Test s (fun x=>¬p x):=by
  apply (Loops.choose u (constant s [false]).computes (constant s [true]).computes).congr
  intro x;by_cases h:p x <;>simp [truth,h]
theorem and_ {p q:α→Prop} (u:Test s p) (v:Test s q):Test s (fun x=>p x∧q x):=by
  apply (Loops.choose u v (constant s [false]).computes).congr
  intro x;by_cases h:p x <;>simp [truth,h]
theorem or_ {p q:α→Prop} (u:Test s p) (v:Test s q):Test s (fun x=>p x∨q x):=by
  apply (Loops.choose u (constant s [true]).computes v).congr
  intro x;by_cases h:p x <;>simp [truth,h]
theorem imp {p q:α→Prop} (u:Test s p) (v:Test s q):Test s (fun x=>p x→q x):=
  replace (or_ (not_ u) v) (fun _=>by tauto)
theorem iff_ {p q:α→Prop} (u:Test s p) (v:Test s q):Test s (fun x=>p x↔q x):=
  replace (and_ (imp u v) (imp v u)) (fun _=>by tauto)
theorem le_ {f g:α→ℕ} (e:N s f) (h:N s g):Test s (fun x=>f x≤g x):=
  replace (not_ (below h e)) (fun _=>Nat.not_lt)
theorem choose {p:α→Prop} {a b:α→ℕ} (u:Test s p) (e:N s a) (h:N s b):
    N s (fun x=>@ite _ (p x) (Classical.propDecidable _) (a x) (b x)):=by
  apply (chooseN u e h).congr;intro x;by_cases H:p x <;>simp [truth,H]
theorem count {n:α→ℕ} (lim:N s n) (p:(x:α)→Fin (n x)→Prop)
    (u:Test (key s (n:=n)) (fun z=>p z.1 z.2)):
    N s (fun x=>(Finset.univ.filter (fun j=>truth (p x j))).card):=by
  let b:=fun (x:α) (j:Fin (n x))=>truth (p x j)
  have tape:=ClausePrefix.Raw.bitsFrom n b lim u
  exact (FilterRank.all_prefix s n b n lim lim tape).congr (fun x=>congrArg tally (FilterRank.entire (b x)))
theorem exists_ {n:α→ℕ} (lim:N s n) (p:(x:α)→Fin (n x)→Prop)
    (u:Test (key s (n:=n)) (fun z=>p z.1 z.2)):Test s (fun x=>∃i,p x i):=by
  apply replace (below (const s 0) (count lim p u));intro x
  rw [Finset.card_pos];simp only [Finset.Nonempty,Finset.mem_filter,Finset.mem_univ,true_and,yes]
theorem all {n:α→ℕ} (lim:N s n) (p:(x:α)→Fin (n x)→Prop)
    (u:Test (key s (n:=n)) (fun z=>p z.1 z.2)):Test s (fun x=>∀i,p x i):=by
  apply replace (not_ (exists_ lim (fun x i=>¬p x i) (not_ u)));intro x;push_neg;rfl
theorem someRow {n:α→ℕ} (lim:N s n) {p:Item n→Prop} (u:Test (key s (n:=n)) p):Test s (fun x=>∃i,p ⟨x,i⟩):=
  exists_ lim (fun x i=>p ⟨x,i⟩) u
theorem everyRow {n:α→ℕ} (lim:N s n) {p:Item n→Prop} (u:Test (key s (n:=n)) p):Test s (fun x=>∀i,p ⟨x,i⟩):=
  all lim (fun x i=>p ⟨x,i⟩) u
theorem countRow {n:α→ℕ} (lim:N s n) {p:Item n→Prop} (u:Test (key s (n:=n)) p):
    N s (fun x=>(Finset.univ.filter (fun i=>truth (p ⟨x,i⟩))).card):=count lim (fun x i=>p ⟨x,i⟩) u
theorem earlierN {f n:α→ℕ} (h:N s f):N (key s (n:=n)) (fun z=>f z.1):=
  (source s n).then_ (h.reindex Sigma.fst)
theorem earlierT {p:α→Prop} {n:α→ℕ} (h:Test s p):Test (key s (n:=n)) (fun z=>p z.1):=
  (source s n).then_ (h.reindex Sigma.fst)
theorem ask {n:α→ℕ} (f:β→α) (old:Computes t (s∘f)) (i:(x:β)→Fin (n (f x))) (ix:N t (fun x=>(i x).val))
    {p:(x:α)→Fin (n x)→Prop} (u:Test (key s (n:=n)) (fun z=>p z.1 z.2)):
    Test t (fun x=>p (f x) (i x)):= (old.both ix).then_ (u.reindex (fun x=>(⟨f x,i x⟩:Item n)))
end Paper7.MainUniform.SparseLogic
#print axioms Paper7.MainUniform.SparseLogic.count
#print axioms Paper7.MainUniform.SparseLogic.all
