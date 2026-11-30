import Paper7.MainUniformSparseLogic
import Paper7.MainUniformSparseCodes

/-! The physical clause universe uses k base-(2n+1) digits per row. All
set operations scan original literal addresses and return exact bits. -/
noncomputable section
namespace Paper7.MainUniform.SparseBits
open MainSparse SparseCodes SparseLogic NativeDfsControl NativeDfsControl.Files Numbers SumDispatch
open scoped BigOperators
variable {α β:Type} {s:α→Word} {t:β→Word} {n:α→ℕ}
abbrev Reader (s:α→Word) (n:α→ℕ) (C:(x:α)→Cl (Fin (n x))):Prop:=
  Test (key s (n:=fun x=>n x*2)) (fun z=>(names (n z.1)).symm z.2∈C z.1)
theorem atLit {C:(x:α)→Cl (Fin (n x))} (u:Reader s n C) (f:β→α) (old:Computes t (s∘f))
    (l:(x:β)→Lit (Fin (n (f x)))) (ix:N t (fun x=>(names _ (l x)).val)):Test t (fun x=>l x∈C (f x)):=by
  apply replace (ask (p:=fun x i=>(names (n x)).symm i∈C x) f old (fun x=>names _ (l x)) ix u)
  intro x;simp only [Equiv.symm_apply_apply]
theorem lift {C:(x:α)→Cl (Fin (n x))} (u:Reader s n C) (f:β→α) (old:Computes t (s∘f)):Reader t (n∘f) (fun x=>C (f x)):=by
  let L:=fun x=>n (f x)*2
  apply atLit u (f∘Sigma.fst) ((source t L).then_ (old.reindex Sigma.fst))
  exact (ordinal t L).congr (fun z=>by simp only [Function.comp_apply,Equiv.apply_symm_apply])
theorem size_ {C:(x:α)→Cl (Fin (n x))} (nv:N s n) (u:Reader s n C):N s (fun x=>(C x).card):=by
  let E:=fun (x:α) (i:Fin (n x*2))=>(names (n x)).symm i∈C x
  apply (count (mul nv (const s 2)) E u).congr;intro x;apply congrArg tally
  have eq_:Finset.univ.filter (fun i=>truth (E x i))=(C x).map (names (n x)).toEmbedding:=by
    ext v;simp only [Finset.mem_filter,Finset.mem_univ,true_and,yes,Finset.mem_map,Equiv.toEmbedding_apply,E]
    exact ⟨fun h=>⟨_,h,(names _).apply_symm_apply v⟩,by rintro ⟨l,h,rfl⟩;simpa only [Equiv.symm_apply_apply]⟩
  dsimp only;rw [eq_,Finset.card_map]
theorem subset_ {C D:(x:α)→Cl (Fin (n x))} (nv:N s n) (u:Reader s n C) (v:Reader s n D):Test s (fun x=>C x⊆D x):=by
  apply replace (everyRow (mul nv (const s 2)) (imp u v))
  intro x;constructor
  · intro h l hit;simpa only [Equiv.symm_apply_apply] using h (names (n x) l) (by simpa only [Equiv.symm_apply_apply] using hit)
  · intro h i;exact fun yes=>h yes
theorem equal_ {C D:(x:α)→Cl (Fin (n x))} (nv:N s n) (u:Reader s n C) (v:Reader s n D):Test s (fun x=>C x=D x):=
  replace (and_ (subset_ nv u v) (subset_ nv v u)) (fun _=>Finset.Subset.antisymm_iff.symm)
theorem diff_ {C D:(x:α)→Cl (Fin (n x))} (u:Reader s n C) (v:Reader s n D):Reader s n (fun x=>C x\D x):=
  replace (and_ u (not_ v)) (fun _=>Finset.mem_sdiff.symm)
theorem rank_ (k:ℕ) (nv:N s n):N s (fun x=>capacity (n x) k):=timesPower k (plus (mul nv (const s 2)) (const s 1))
theorem digit_ {k:ℕ} (nv:N s n) (c:(x:α)→Code (n x) k) (ix:N s (fun x=>(c x).val))
    (j:α→Fin k) (jx:N s (fun x=>(j x).val)):N s (fun x=>(digit (c x) (j x)).val):=by
  let base:=fun x=>n x*2+1
  have base_:N s base:=plus (mul nv (const s 2)) (const s 1)
  have pw:=TupleWords.Grid.power s base (fun x=>(j x).val) (fun x=>base x^k)
    (fun _=>Nat.succ_pos _) (fun x=>Nat.pow_le_pow_right (Nat.succ_pos _) (j x).isLt.le) base_ jx (timesPower k base_)
  exact rem_ (quot ix pw (fun _=>Nat.pow_pos (Nat.succ_pos _))) base_ (fun _=>Nat.succ_pos _)

theorem coded {k:ℕ} (nv:N s n) (c:(x:α)→Code (n x) k) (ix:N s (fun x=>(c x).val)):Reader s n (fun x=>clause (c x)):=by
  let L:=fun x=>n x*2;let row:=key s (n:=L);let k_:=fun _:Item L=>k
  let z:=key row (n:=k_)
  let vars:=fun a:Item k_=>n a.1.1
  let C:=fun a:Item k_=>c a.1.1
  have v:N z vars:=earlierN (earlierN nv)
  have p:N z (fun a=>(C a).val):=earlierN (earlierN ix)
  have term_:=digit_ v C p Sigma.snd (ordinal row k_)
  have ix_:N z (fun a=>a.1.2.val):=earlierN (ordinal s L)
  apply replace (someRow (const row k) (natural term_ ix_));intro a
  rw [mem];simp only [Equiv.apply_symm_apply]
  apply exists_congr;intro j
  exact ⟨fun h=>Fin.ext h,fun h=>congrArg (fun u:Fin (n a.1*2+1)=>u.val) h⟩
theorem first_ {k:ℕ} (nv:N s n) (c:(x:α)→Code (n x) k) (ix:N s (fun x=>(c x).val)):Test s (fun x=>first (c x)):=by
  let total:=fun x=>capacity (n x) k;let z:=key s (n:=total)
  have v:N z (fun a=>n a.1):=earlierN nv
  have l:=coded v Sigma.snd (ordinal s total)
  have r:=coded v (fun a=>c a.1) (earlierN ix)
  exact all (rank_ k nv) _ (imp (below (ordinal s total) (earlierN ix)) (not_ (equal_ v l r)))
end Paper7.MainUniform.SparseBits
#print axioms Paper7.MainUniform.SparseBits.coded
#print axioms Paper7.MainUniform.SparseBits.first_
