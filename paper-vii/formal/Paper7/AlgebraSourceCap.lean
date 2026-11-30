import Paper7.AlgebraSeatedWords
import Paper7.AlgebraRealMenu
import Paper7.FinitePrecisionPersistedPorts

/-! Exactly one sixty-fourth of all real ports of either orientation
belongs to each local group; the supplied group capacities and the
original active root threshold follow on the actual graph. -/

namespace Paper7.SourceSeats
open NativeNetwork NativePackets NativeShadow NativeMesh ModeLabels
open scoped BigOperators

variable {a b r:ℕ}
abbrev Rest (d:Fin a) (r:ℕ) := {j:Fin a // j≠d}→Fin r
abbrev Tail (d:Fin a) (r b:ℕ) := (Rest d r × Word a r) × (Copies b × Slot a)
def direction (s:Bool) (a r:ℕ) : Cell a r ≃ Cell a r :=
  if s then Equiv.prodComm _ _ else Equiv.refl _
def orient (s:Bool) (d:Fin a) : Seat a r b ≃ ((Fin r × Rest d r) × Word a r) × (Copies b × Slot a) :=
  (chart a r b).trans (Equiv.prodCongr ((direction s a r).trans
    (Equiv.prodCongr (Equiv.funSplitAt d (Fin r)) (Equiv.refl _))) (Equiv.refl _))

def slice (s:Bool) (d:Fin a) (g:Fin r) :
    {z:Seat a r b // ((orient s d z).1.1).1=g} ≃ Tail d r b where
  toFun z:=((((orient s d z.val).1.1).2,(orient s d z.val).1.2),(orient s d z.val).2)
  invFun z:=⟨(orient s d).symm (((g,z.1.1),z.1.2),z.2),by rw [Equiv.apply_symm_apply]⟩
  left_inv :=by intro z;apply Subtype.ext;apply (orient s d).injective;rw [Equiv.apply_symm_apply];exact Prod.ext (Prod.ext (Prod.ext z.property.symm rfl) rfl) rfl
  right_inv :=by intro z;simp only [Equiv.apply_symm_apply]

def capacity (a r b:ℕ) := r^(a-1)*r^a*(b*4*2^a)

theorem tail_size (d:Fin a) : Fintype.card (Tail d r b)=capacity a r b := by
  have hj:Fintype.card {j:Fin a//j≠d}=a-1:=by
    simpa only [Fintype.card_fin,Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun j:Fin a=>j=d)
  simp [Tail,Rest,Word,Copies,Slot,capacity,hj,Nat.mul_assoc]

private def portEq {E V Z:Type} (lbl:V→Z) (ep:E→V) (g:Z) :
    ((v:{v:V // lbl v=g}) × {e:E // ep e=v.val}) ≃ {e:E // lbl (ep e)=g} where
  toFun z:=⟨z.2.val,(congrArg lbl z.2.property).trans z.1.property⟩
  invFun e:=⟨⟨ep e.val,e.property⟩,⟨e.val,rfl⟩⟩
  left_inv :=by rintro ⟨⟨v,hv⟩,⟨e,he⟩⟩;cases he;rfl
  right_inv _:=rfl

variable {A:Type} [CommRing A] (N:Net A) (E:Seat a r b≃N.E) (row:N.V→Word a r) (col:N.W→Word a r)
variable (lab:∀z:Seat a r b,(row (N.left (E z)),col (N.right (E z)))=cell z)

noncomputable def rows (d:Fin a) (g:Fin r) :
    ChildRows (pack N E) (owners N E row col lab d) g ≃ Tail d r b :=
  (((Equiv.ofBijective _ (PersistedPorts.row_bijective (pack N E) (owners N E row col lab d) g)).trans
    (portEq (fun v=>row v d) N.left g)).trans
    (Equiv.subtypeEquiv E.symm (fun e=>by
      have h:=congrArg (fun q:Cell a r=>q.1 d) (lab (E.symm e))
      rw [Equiv.apply_symm_apply] at h
      change (row (N.left e) d=g) ↔ (cell (E.symm e)).1 d=g
      exact (congrArg (·=g) h).to_iff))).trans (slice false d g)

noncomputable def cols (d:Fin a) (g:Fin r) :
    ChildCols (pack N E) (owners N E row col lab d) g ≃ Tail d r b :=
  (((Equiv.ofBijective _ (PersistedPorts.col_bijective (pack N E) (owners N E row col lab d) g)).trans
    (portEq (fun v=>col v d) N.right g)).trans
    (Equiv.subtypeEquiv E.symm (fun e=>by
      have h:=congrArg (fun q:Cell a r=>q.2 d) (lab (E.symm e))
      rw [Equiv.apply_symm_apply] at h
      change (col (N.right e) d=g) ↔ (cell (E.symm e)).2 d=g
      exact (congrArg (·=g) h).to_iff))).trans (slice true d g)

theorem exact_capacity (d:Fin a) : r*capacity a r b=Fintype.card (Seat a r b) := by
  have e:a-1+1=a:=by have:=d.isLt;omega
  simp only [capacity,Seat,Page,Cell,Copies,Slot,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [show r*(r^(a-1)*r^a*(b*4*2^a))=(r^(a-1)*r)*r^a*(b*4)*2^a by ring,←pow_succ,e]

variable (M:Net A) (V:Seat a 64 b≃M.E) (lr:M.V→Word a 64) (lc:M.W→Word a 64)
variable (cells:∀z:Seat a 64 b,(lr (M.left (V z)),lc (M.right (V z)))=cell z)

noncomputable def space (d:Fin a) : Padding (pack M V) (owners M V lr lc cells d) where
  capacity:=capacity a 64 b
  row g:=((rows M V lr lc cells d g).trans (Fintype.equivFinOfCardEq (tail_size d))).toEmbedding
  col g:=((cols M V lr lc cells d g).trans (Fintype.equivFinOfCardEq (tail_size d))).toEmbedding
  padded:=by rw [exact_capacity d,Fintype.card_congr V];omega

#print axioms rows
#print axioms cols
#print axioms exact_capacity
#print axioms space
end Paper7.SourceSeats

namespace Paper7.SourceSchedule
theorem active_root {s₀ m₀ s:ℕ} (k:=level s₀ m₀) (M:=physical k)
    (hk:k=level s₀ m₀) (hm:M=physical k) (balance:s+m₀=M+s₀) :
    (s+k.sqrt-1)/k.sqrt<M := by
  subst M;subst k
  let k:=level s₀ m₀
  let M:=physical k
  have v:=volume s₀ m₀
  have hk:6≤k:=level_large
  have sq:2≤k.sqrt:=Nat.le_sqrt.mpr (by omega)
  have pos:0<k.sqrt:=by omega
  change s+m₀=M+s₀ at balance
  change 48*(s₀+m₀+2)≤M at v
  change (s+k.sqrt-1)/k.sqrt<M
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  have mm:1≤M:=by omega
  have lower:=Nat.mul_le_mul_left (M-1) sq
  have pp: M*k.sqrt=(M-1)*k.sqrt+k.sqrt:=by rw [←Nat.succ_mul];exact congrArg (·*k.sqrt) (show M=(M-1).succ by omega)
  omega

#print axioms active_root
end Paper7.SourceSchedule
