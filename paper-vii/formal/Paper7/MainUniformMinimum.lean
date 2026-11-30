import Paper7.MainUniformLabelSampling

/-! A deterministic polynomial-time least-index minimizer. It compares
the actual integer returns of the supplied table program and includes
both indices in the numerical tie break. -/
noncomputable section
namespace Paper7.MainUniform.Minimum
open NativeDfsControl NativeDfsControl.Files Numbers Labels
open scoped BigOperators

def rank {n:ℕ} (f:Fin n→ℕ) (i:Fin n):ℕ:=f i*n+i.val
theorem rank_inj {n:ℕ} (f:Fin n→ℕ):Function.Injective (rank f):=by
  intro i j h
  have z:=congrArg (·%n) h
  simp only [rank,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at z
  exact Fin.ext z

theorem minimizer {n:ℕ} (pos:0<n) (f:Fin n→ℕ):∃i:Fin n,∀j,rank f i≤rank f j:=by
  letI:Nonempty (Fin n):=⟨⟨0,pos⟩⟩
  obtain ⟨i,_,best⟩:=Finset.exists_min_image Finset.univ (rank f) Finset.univ_nonempty
  exact ⟨i,fun j=>best j (Finset.mem_univ _)⟩
def chosen {n:ℕ} (pos:0<n) (f:Fin n→ℕ):Fin n:=(minimizer pos f).choose

theorem best {n:ℕ} (pos:0<n) (f:Fin n→ℕ) (i:Fin n):f (chosen pos f)≤f i:=by
  have h:rank f (chosen pos f)≤rank f i:=(minimizer pos f).choose_spec i
  by_contra! bad
  have z:=Nat.mul_le_mul_right n bad
  rw [Nat.succ_mul] at z
  unfold rank at h;have:=i.isLt;omega

def lower {n:ℕ} (f:Fin n→ℕ) (i:Fin n):ℕ:=∑j:Fin n,if rank f j<rank f i then 1 else 0
theorem lower_zero {n:ℕ} (pos:0<n) (f:Fin n→ℕ) (i:Fin n):lower f i=0 ↔ i=chosen pos f:=by
  have row:lower f i=0 ↔ ∀j,rank f i≤rank f j:=by
    simp [lower]
  rw [row]
  constructor
  · intro le_
    apply rank_inj f
    exact le_antisymm (le_ _) ((minimizer pos f).choose_spec _)
  · rintro rfl;exact (minimizer pos f).choose_spec

theorem computed {α:Type} (s:α→Word) (n:α→ℕ) (f:(x:α)→Fin (n x)→ℕ) (pos:∀x,0<n x)
    (cap:N s n)
    (entry:N (fun v:Σx,Fin (n x)=>pair (s v.1) (tally v.2.val)) (fun v=>f v.1 v.2)):
    N s (fun x=>(chosen (pos x) (f x)).val):=by
  let ctx:=fun v:Σx,Fin (n x)=>pair (s v.1) (tally v.2.val)
  have limit:N ctx (fun x=>n x.1):=(copy ctx).computes.first.then_ (cap.reindex Sigma.fst)
  have ranks:N ctx (fun x=>rank (f x.1) x.2):=plus (mul entry limit) (copy ctx).computes.second
  let duel:=fun d:Σx:Σy,Fin (n y),Fin (n x.1)=>pair (ctx d.1) (tally d.2.val)
  have old:N duel (fun d=>rank (f d.1.1) d.1.2):=(copy duel).computes.first.then_ (ranks.reindex Sigma.fst)
  let challenger:=fun d:Σx:Σy,Fin (n y),Fin (n x.1)=>(⟨d.1.1,d.2⟩:Σy,Fin (n y))
  have nextInput:Computes duel (ctx∘challenger):=(copy duel).computes.first.first.both (copy duel).computes.second
  have new_:N duel (fun d=>rank (f d.1.1) d.2):=nextInput.then_ (ranks.reindex challenger)
  have flag:=chooseN (lt_ new_ old) (const duel 1) (const duel 0)
  have nflag:N duel (fun d=>if rank (f d.1.1) d.2<rank (f d.1.1) d.1.2 then 1 else 0):=
    flag.congr (fun d=>by simp only [decide_eq_true_eq])
  have below:N ctx (fun x=>lower (f x.1) x.2):=sumFin ctx _ _ (fun x=>pos x.1) limit nflag
  have accept:=chooseN (equals below (const ctx 0)) (copy ctx).computes.second (const ctx 0)
  have winner:N ctx (fun x=>if lower (f x.1) x.2=0 then x.2.val else 0):=
    accept.congr (fun x=>by simp only [decide_eq_true_eq])
  apply (sumFin s n (fun x i=>if lower (f x) i=0 then i.val else 0) pos cap winner).congr;intro x;dsimp only
  simp only [lower_zero (pos x) (f x),Finset.sum_ite_eq',Finset.mem_univ,if_true]

end Paper7.MainUniform.Minimum
#print axioms Paper7.MainUniform.Minimum.best
#print axioms Paper7.MainUniform.Minimum.computed
