import Paper7.AlgebraSwitchEdges
import Paper7.AlgebraPhysicalPermissions

/-! Four-tuples use consecutive physical vertices in any chosen order
on the full universe. Unused vertices remain singletons in its real
rotation. The compiled ordinary permission CNF on the loopless
complete directed graph realizes the product through one live sign on
each of the chosen internal arcs. -/

namespace Paper7.HCSwitch

open Equiv Equiv.Perm MatchingPermutation HamiltonianWitness HamiltonianPolynomial PermanentEncoding HCPermissions
open scoped Classical BigOperators

variable {k N:ℕ}

def index (fit:4*k≤N) (x:Fin k×Fin 4) : Fin N := ⟨4*x.1.val+x.2.val,by have:=x.1.isLt;have:=x.2.isLt;omega⟩

theorem index_injective (fit:4*k≤N) : Function.Injective (index fit) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have he:=congrArg Fin.val h
  change 4*a.val+i.val=4*b.val+j.val at he
  apply Prod.ext
  · apply Fin.ext;change a.val=b.val;omega
  · apply Fin.ext;change i.val=j.val;omega


private theorem rotate_succ {q N:ℕ} (h:q+1<N) :
    finRotate N (⟨q,by omega⟩:Fin N)=⟨q+1,h⟩ := by
  cases N with
  | zero=>omega
  | succ n=>exact finRotate_of_lt (by omega)

noncomputable def ring (fit:4*k≤N) (σ:Equiv.Perm (Fin N)) : Blocks (Fin k) (Fin N) where
  port:=⟨σ ∘ index fit,σ.injective.comp (index_injective fit)⟩
  tour:=σ*finRotate N*σ⁻¹
  next_in:=by
    intro b i
    change (σ*finRotate N*σ⁻¹) (σ (index fit (b,i.castSucc)))=σ (index fit (b,i.succ))
    simp only [Perm.mul_apply,Perm.inv_apply_self]
    apply σ.injective.eq_iff.mpr
    exact rotate_succ (show 4*b.val+i.val+1<N by have:=b.isLt;have:=i.isLt;omega)
  spanning:=by simpa [Set.image_univ] using (RootedWalk.rotation_spans N).conj (g:=σ)

theorem avoids_self (hN:2≤N) (σ:Equiv.Perm (Fin N)) (u:Fin N) :
    (σ*finRotate N*σ⁻¹) u≠u := by
  obtain ⟨i,rfl⟩:=σ.surjective u
  simp only [Perm.mul_apply,Perm.inv_apply_self]
  obtain ⟨n,hn⟩:=Nat.exists_eq_add_of_le hN
  rw [Nat.add_comm] at hn;subst N
  simp

def loopless (N:ℕ) (v w:Fin N) := decide (v≠w)

theorem edge_loopless {B:Type} [Fintype B] [DecidableEq B] (S:Blocks B (Fin N)) (nofix:∀u,S.tour u≠u) {u w:Fin N} (h:edge S u w) :
    loopless N u w=true := by
  apply decide_eq_true
  intro e;subst w
  by_cases H:Other S u
  · exact nofix u (h.2.2.2 H).symm
  · obtain ⟨b,hb⟩:=Classical.not_forall.mp H
    have atV:u=v S b 0 ∨ u=v S b 1 ∨ u=v S b 2:=by by_contra! z;exact hb z
    rcases atV with rfl|rfl|rfl
    · rcases h.1 b rfl with q|q <;> exact different S b (by decide) q
    · rcases h.2.1 b rfl with q|q <;> exact different S b (by decide) q
    · rcases h.2.2.1 b rfl with q|q <;> exact different S b (by decide) q

theorem chosen_edges (G:Fin N→Fin N→Bool) (P:Fin N→Fin N→Prop) (z:CycleSet (src G) (dst G)) :
    (∀e:Edge G,z.val.val e=true→P e.val.1 e.val.2) ↔ ∀v,P v (((supportedEquiv G) z).val.val v) := by
  constructor
  · intro h v
    let e:=chosen (src G) (dst G) z.val.val z.val.property v
    have hh:=chosen_spec (src G) (dst G) z.val.val z.val.property v
    have p:=h e hh.2
    change P v e.val.2
    exact hh.1 ▸ p
  · intro h e he
    have eq:=chosen_unique (src G) (dst G) z.val.val z.val.property (src G e) e ⟨rfl,he⟩
    have p:=h e.val.1
    change P e.val.1 (dst G (chosen (src G) (dst G) z.val.val z.val.property (src G e))) at p
    rw [←eq] at p;exact p

noncomputable def filtered (G:Fin N→Fin N→Bool) (P:Fin N→Fin N→Prop) (fits:∀v w,P v w→G v w=true) :
    {z:CycleSet (src G) (dst G) //∀e,z.val.val e=true→decide (P e.val.1 e.val.2)=true} ≃
    {f:Equiv.Perm (Fin N) // (∀v,P v (f v)) ∧ f.IsCycleOn Set.univ} :=
  ((supportedEquiv G).subtypeEquiv (q:=fun f:Supported G=>∀v,P v (f.val.val v)) (fun z=>by simp only [decide_eq_true_eq];exact chosen_edges G P z)).trans
    {toFun:=fun f=>⟨f.val.val.val,f.property,f.val.property⟩
     invFun:=fun f=>⟨⟨⟨f.val,fun v=>fits _ _ (f.property.1 v)⟩,f.property.2⟩,f.property.1⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}

theorem true_restriction {K:ℕ} (j:Fin K) (root:Fin N) (hN:2≤N) (fit:4*k≤N) (σ:Equiv.Perm (Fin N))
    (pick:Fin k→Bool→Fin 3) (sign:Fin k→Bool→Bool) :
    Fintype.card (OrdinaryPermissions.model (ordinary (loopless N) root (fun _=>true)
      (fun e i=>if i=j then decide (enabled (ring fit σ) pick sign e.val.1 e.val.2) else true)))=
      ∏b,((sign b false).toNat+(sign b true).toNat) := by
  let S:=ring fit σ
  let P:=enabled S pick sign
  let legal:=filtered (loopless N) P (fun _ _ h=>edge_loopless S (avoids_self hN σ) h.1)
  apply (ordinary_cube (loopless N) root j (fun e=>decide (P e.val.1 e.val.2))).trans
  rw [Fintype.card_congr (legal.trans (pathChoices S pick sign).symm),Fintype.card_pi]
  exact Finset.prod_congr rfl fun _ _=>local_choices _

#print axioms ring
#print axioms chosen_edges
#print axioms true_restriction

end Paper7.HCSwitch
