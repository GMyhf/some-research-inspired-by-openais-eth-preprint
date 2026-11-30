import Paper7.NativeBarrierSeats
import Paper7.AlgebraSourceCap

namespace Paper7.NativeBarrierSeats
open NativeNetwork NativePackets NativeShadow
attribute [local instance] Classical.propDecidable
variable {a b r:ℕ}

abbrev Rest (d:Fin a) (r:ℕ):={j:Fin a//j≠d}→Fin r
abbrev Tail (d:Fin a) (r b:ℕ):=(Rest d r×SourceSeats.Word a r)×(Fin b×SourceSeats.Slot a)
def orient (s:Bool) (d:Fin a):Seat a r b≃
    ((Fin r×Rest d r)×SourceSeats.Word a r)×(Fin b×SourceSeats.Slot a):=
  (chart a r b).trans (Equiv.prodCongr ((SourceSeats.direction s a r).trans
    (Equiv.prodCongr (Equiv.funSplitAt d (Fin r)) (Equiv.refl _))) (Equiv.refl _))
def slice (s:Bool) (d:Fin a) (g:Fin r):
    {z:Seat a r b//((orient s d z).1.1).1=g}≃Tail d r b where
  toFun z:=((((orient s d z.val).1.1).2,(orient s d z.val).1.2),(orient s d z.val).2)
  invFun z:=⟨(orient s d).symm (((g,z.1.1),z.1.2),z.2),by rw [Equiv.apply_symm_apply]⟩
  left_inv:=by intro z;apply Subtype.ext;apply (orient s d).injective;rw [Equiv.apply_symm_apply];exact Prod.ext (Prod.ext (Prod.ext z.property.symm rfl) rfl) rfl
  right_inv:=by intro z;simp only [Equiv.apply_symm_apply]
def capacity (a r b:ℕ):=r^(a-1)*r^a*(b*2^a)

theorem tail_size (d:Fin a):Fintype.card (Tail d r b)=capacity a r b:=by
  have hj:Fintype.card {j:Fin a//j≠d}=a-1:=by
    simpa only [Fintype.card_fin,Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun j:Fin a=>j=d)
  simp [Tail,Rest,SourceSeats.Word,SourceSeats.Slot,capacity,hj,Nat.mul_assoc]

private def portEq {E V Z:Type} (lbl:V→Z) (ep:E→V) (g:Z):
    ((v:{v:V//lbl v=g})×{e:E//ep e=v.val})≃{e:E//lbl (ep e)=g} where
  toFun z:=⟨z.2.val,(congrArg lbl z.2.property).trans z.1.property⟩
  invFun e:=⟨⟨ep e.val,e.property⟩,⟨e.val,rfl⟩⟩
  left_inv:=by rintro ⟨⟨v,hv⟩,⟨e,he⟩⟩;cases he;rfl
  right_inv _:=rfl

variable {A:Type} [CommRing A] (N:Net A) (E:Seat a r b≃N.E)
variable (row:N.V→SourceSeats.Word a r) (col:N.W→SourceSeats.Word a r)
variable (lab:∀z:Seat a r b,(row (N.left (E z)),col (N.right (E z)))=cell z)

noncomputable def rows (d:Fin a) (g:Fin r):
    ChildRows (pack N E) (owners N E row col lab d) g≃Tail d r b:=
  (((Equiv.ofBijective _ (PersistedPorts.row_bijective (pack N E) (owners N E row col lab d) g)).trans
    (portEq (fun v=>row v d) N.left g)).trans
    (Equiv.subtypeEquiv E.symm (fun e=>by
      have h:=congrArg (fun q:SourceSeats.Cell a r=>q.1 d) (lab (E.symm e))
      rw [Equiv.apply_symm_apply] at h
      change (row (N.left e) d=g)↔(cell (E.symm e)).1 d=g
      exact (congrArg (·=g) h).to_iff))).trans (slice false d g)
noncomputable def cols (d:Fin a) (g:Fin r):
    ChildCols (pack N E) (owners N E row col lab d) g≃Tail d r b:=
  (((Equiv.ofBijective _ (PersistedPorts.col_bijective (pack N E) (owners N E row col lab d) g)).trans
    (portEq (fun v=>col v d) N.right g)).trans
    (Equiv.subtypeEquiv E.symm (fun e=>by
      have h:=congrArg (fun q:SourceSeats.Cell a r=>q.2 d) (lab (E.symm e))
      rw [Equiv.apply_symm_apply] at h
      change (col (N.right e) d=g)↔(cell (E.symm e)).2 d=g
      exact (congrArg (·=g) h).to_iff))).trans (slice true d g)

theorem exact_capacity (d:Fin a):r*capacity a r b=Fintype.card (Seat a r b):=by
  have e:a-1+1=a:=by have:=d.isLt;omega
  simp only [capacity,Seat,Page,SourceSeats.Cell,SourceSeats.Slot,SourceSeats.Word,
    Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [show r*(r^(a-1)*r^a*(b*2^a))=(r^(a-1)*r)*r^a*b*2^a by ring,←pow_succ,e]

variable (M:Net A) (V:Seat a 64 b≃M.E) (lr:M.V→SourceSeats.Word a 64) (lc:M.W→SourceSeats.Word a 64)
variable (cells:∀z:Seat a 64 b,(lr (M.left (V z)),lc (M.right (V z)))=cell z)
noncomputable def space (d:Fin a):Padding (pack M V) (owners M V lr lc cells d) where
  capacity:=capacity a 64 b
  row g:=((rows M V lr lc cells d g).trans (Fintype.equivFinOfCardEq (tail_size d))).toEmbedding
  col g:=((cols M V lr lc cells d g).trans (Fintype.equivFinOfCardEq (tail_size d))).toEmbedding
  padded:=by rw [exact_capacity d,Fintype.card_congr V];omega

end Paper7.NativeBarrierSeats
#print axioms Paper7.NativeBarrierSeats.space
