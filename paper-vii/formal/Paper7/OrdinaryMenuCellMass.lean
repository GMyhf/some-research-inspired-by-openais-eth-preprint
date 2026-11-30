import Paper7.AlgebraSourceCap
import Paper7.FourCloneMomentCollision
/-! The lower half of the original full-cell collision certificate.
Counting compatible ordered cells before taking any projection gives both
the one-symbol and the two-matching-symbol real-wire counts. -/
noncomputable section
namespace Paper7.OrdinaryMenuCells
open scoped Classical BigOperators
open SourceSeats
variable {E K:Type} [Fintype E] [Fintype K]
def count (key:E→K) (k:K):ℕ:=Fintype.card {e//key e=k}
def full (key:E→K) (delta:ℕ):Prop:=
  let M:=Fintype.card E;let D:=Fintype.card K
  (∑k,((D:ℤ)*count key k-M)^2)≤2*(M:ℤ)*delta*D^2
theorem near (key:E→K) (delta:ℕ) (cert:full key delta)
    (finite:32*delta*(Fintype.card K)^2≤Fintype.card E) (k:K):
    3*Fintype.card E≤4*Fintype.card K*count key k:=by
  let M:ℤ:=Fintype.card E;let D:ℤ:=Fintype.card K;let x:ℤ:=count key k
  have one:((D*x-M)^2)≤2*M*delta*D^2:=(Finset.single_le_sum
    (f:=fun u:K=>(D*(count key u:ℤ)-M)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ k)).trans cert
  have den:32*(delta:ℤ)*D^2≤M:=by dsimp only [D,M];exact_mod_cast finite
  have non:0≤M:=Int.natCast_nonneg _
  have pos:0≤D*x:=mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have big:3*M≤4*D*x:=by
    by_contra! small
    have prod:=mul_pos (sub_pos.mpr small) (show 0<5*M-4*D*x by linarith)
    nlinarith only [one,prod,mul_nonneg non (sub_nonneg.mpr den)]
  dsimp only [M,D,x] at big
  exact_mod_cast big

def cells {P:K→Prop} (key:E→K):{e//P (key e)}≃((k:{k//P k})×{e//key e=k.val}) where
  toFun e:=⟨⟨key e.val,e.property⟩,e.val,rfl⟩
  invFun v:=⟨v.2.val,v.2.prop.symm ▸ v.1.prop⟩
  left_inv _:=rfl
  right_inv u:=by rcases u with ⟨⟨v,p⟩,⟨e,eq_⟩⟩;change key e=v at eq_;subst v;rfl

theorem collect (key:E→K) (P:K→Prop) (lo:∀k,3*Fintype.card E≤4*Fintype.card K*count key k):
    Fintype.card {k//P k}*(3*Fintype.card E)≤4*Fintype.card K*Fintype.card {e//P (key e)}:=by
  rw [Fintype.card_congr (cells (P:=P) key),Fintype.card_sigma,Finset.mul_sum]
  have sum_:=Finset.sum_le_sum (s:=Finset.univ) (fun z _=>lo (z:{k//P k}).val)
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,count] using sum_

variable {a r:ℕ}
def rowKeys (i:Fin a) (g:Fin r):
    {c:Cell a r//c.1 i=g}≃(Rest i r×SourceSeats.Word a r) where
  toFun c:=(((Equiv.funSplitAt i (Fin r)) c.val.1).2,c.val.2)
  invFun v:=⟨((Equiv.funSplitAt i (Fin r)).symm (g,v.1),v.2),by simp [Equiv.funSplitAt]⟩
  left_inv x:=by
    apply Subtype.ext;refine Prod.ext ?_ rfl
    apply (Equiv.funSplitAt i (Fin r)).injective;rw [Equiv.apply_symm_apply];exact Prod.ext x.prop.symm rfl
  right_inv v:=by refine Prod.ext ?_ rfl;exact congrArg Prod.snd (Equiv.apply_symm_apply (Equiv.funSplitAt i (Fin r)) (g,v.1))
def bothKeys (i:Fin a) (g:Fin r):
    {c:Cell a r//c.1 i=g ∧ c.2 i=g}≃(Rest i r×Rest i r) where
  toFun c:=(((Equiv.funSplitAt i (Fin r)) c.val.1).2,((Equiv.funSplitAt i (Fin r)) c.val.2).2)
  invFun v:=⟨((Equiv.funSplitAt i (Fin r)).symm (g,v.1),(Equiv.funSplitAt i (Fin r)).symm (g,v.2)),by simp [Equiv.funSplitAt]⟩
  left_inv x:=by
    apply Subtype.ext;apply Prod.ext
    · apply (Equiv.funSplitAt i (Fin r)).injective;rw [Equiv.apply_symm_apply];exact Prod.ext x.prop.1.symm rfl
    · apply (Equiv.funSplitAt i (Fin r)).injective;rw [Equiv.apply_symm_apply];exact Prod.ext x.prop.2.symm rfl
  right_inv v:=by
    rcases v with ⟨x,y⟩
    let e:=Equiv.funSplitAt i (Fin r)
    change ((e (e.symm (g,x))).2,(e (e.symm (g,y))).2)=(x,y)
    rw [e.apply_symm_apply,e.apply_symm_apply]
theorem rest (i:Fin a):Fintype.card (Rest i r)*r=r^a:=by
  have hyp:=Fintype.card_congr (Equiv.funSplitAt i (Fin r))
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at hyp
  simp only [Rest,Fintype.card_fun,Fintype.card_fin];rw [Nat.mul_comm];exact hyp.symm

theorem cardinalities (i:Fin a) (g:Fin r):
    (Fintype.card {c:Cell a r//c.1 i=g})*r=Fintype.card (Cell a r) ∧
    (Fintype.card {c:Cell a r//c.1 i=g ∧ c.2 i=g})*(r*r)=Fintype.card (Cell a r):=by
  rw [Fintype.card_congr (rowKeys i g),Fintype.card_congr (bothKeys i g)]
  simp only [Cell,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  let t:=r^Fintype.card {j:Fin a//j≠i}
  have cover:t*r=r^a:=by simpa only [Rest,Fintype.card_fun,Fintype.card_fin] using (rest (r:=r) i)
  constructor
  · change t*r^a*r=r^a*r^a;rw [←cover];ring
  · change t*t*(r*r)=r^a*r^a;rw [←cover];ring

theorem marginals (key:E→Cell a r) (delta:ℕ) (cert:full key delta)
    (finite:32*delta*(Fintype.card (Cell a r))^2≤Fintype.card E) (i:Fin a) (g:Fin r):
    3*Fintype.card E≤4*r*Fintype.card {e//(key e).1 i=g} ∧
    3*Fintype.card E≤4*(r*r)*Fintype.card {e//(key e).1 i=g ∧ (key e).2 i=g}:=by
  let D:=Fintype.card (Cell a r)
  have hrow:=collect key (fun c=>c.1 i=g) (near key delta cert finite)
  have hboth:=collect key (fun c=>c.1 i=g ∧ c.2 i=g) (near key delta cert finite)
  obtain ⟨x,y⟩:=cardinalities i g
  let z:Cell a r:=(fun _=>g,fun _=>g)
  let R:={c:Cell a r//c.1 i=g}
  let U:={c:Cell a r//c.1 i=g ∧ c.2 i=g}
  have rr:0<Fintype.card R:=Fintype.card_pos_iff.mpr ⟨⟨z,rfl⟩⟩
  have uu:0<Fintype.card U:=Fintype.card_pos_iff.mpr ⟨⟨z,rfl,rfl⟩⟩
  simp only [←Nat.card_eq_fintype_card] at x y hrow hboth rr uu ⊢
  constructor
  · apply Nat.le_of_mul_le_mul_left (c:=Nat.card R) _ rr
    calc _≤_:=hrow
         _=_:=by rw [←x];ring
  · apply Nat.le_of_mul_le_mul_left (c:=Nat.card U) _ uu
    calc _≤_:=hboth
         _=_:=by rw [←y];ring
end Paper7.OrdinaryMenuCells
#print axioms Paper7.OrdinaryMenuCells.near
#print axioms Paper7.OrdinaryMenuCells.marginals
