import Paper7.MainUniformSparseSetFile
import Paper7.MainUniformSparsePick

/-! Both disjoint children are computed from the live clause mask and
the selected heart. Every petal is a real difference of a selected clause,
and the right child also contains the actual negated units. -/
noncomputable section
namespace Paper7.MainUniform.SparseBits
open MainSparse SparseCodes SparseLogic NativeDfsControl NativeDfsControl.Files Numbers SumDispatch
variable {α:Type} {s:α→Word} {n:α→ℕ} {k:ℕ}
theorem union_ {F G:(x:α)→Form (Fin (n x))} (db:Matrix s n k F) (gb:Matrix s n k G):Matrix s n k (fun x=>F x∪G x):=
  replace (or_ db gb) (fun _=>Finset.mem_union.symm)
theorem singleton_ {H:(x:α)→Cl (Fin (n x))} (nv:N s n) (heart:Reader s n H):Matrix s n k (fun x=>{H x}):=by
  let Q:=fun x=>capacity (n x) k;have v:=earlierN (n:=Q) nv
  exact replace (equal_ v (column k nv) (lift heart Sigma.fst (source s Q))) (fun _=>Finset.mem_singleton.symm)
theorem selected_ {F:(x:α)→Form (Fin (n x))} {H:(x:α)→Cl (Fin (n x))} {c:α→ℕ} (nv:N s n)
    (db:Matrix s n k F) (heart:Reader s n H) (c_:N s c):Matrix s n k (fun x=>selected (F x) (c x) (H x)):=by
  let Q:=fun x=>capacity (n x) k;have v:=earlierN (n:=Q) nv;have field_:=column k nv
  have h:=lift heart Sigma.fst (source s Q)
  exact replace (and_ db (and_ (natural (size_ v field_) (earlierN c_)) (subset_ v h field_))) (fun _=>by simp only [selected,Finset.mem_filter])
theorem remaining_ {F:(x:α)→Form (Fin (n x))} {H:(x:α)→Cl (Fin (n x))} {c:α→ℕ} (nv:N s n)
    (db:Matrix s n k F) (heart:Reader s n H) (c_:N s c):Matrix s n k (fun x=>remaining (F x) (c x) (H x)):=
  replace (and_ db (not_ (selected_ nv db heart c_))) (fun _=>by simp only [remaining,Finset.mem_sdiff])
theorem petals_ {F:(x:α)→Form (Fin (n x))} {H:(x:α)→Cl (Fin (n x))} {c:α→ℕ} (nv:N s n) (width:∀x,widthAtMost (F x) k)
    (db:Matrix s n k F) (heart:Reader s n H) (c_:N s c):Matrix s n k (fun x=>petals (F x) (c x) (H x)):=by
  let Q:=fun x=>capacity (n x) k;let row:=key s (n:=Q);let Q':=fun z:Item Q=>Q z.1
  have v:=earlierN (n:=Q) nv;have v':=earlierN (n:=Q') v
  have from_:=column k v
  have head:=lift (lift heart Sigma.fst (source s Q)) Sigma.fst (source row Q')
  have target:=lift (column k nv) Sigma.fst (source row Q')
  have eq_:=equal_ v' (diff_ from_ head) target
  have pick:=transport (selected_ nv db heart c_) Sigma.fst (source s Q)
  have check:=some_ v pick (fun z C hit=>width z.1 C (Finset.mem_filter.mp hit).1) (fun z D=>D\H z.1=clause z.2) eq_
  exact replace check (fun _=>by simp only [petals,Finset.mem_image])
theorem units_iff_row {m:ℕ} (H C:Cl (Fin m)):
    C∈units H↔C.card=1 ∧ ∃l∈C,flip l∈H:=by
  constructor
  · intro h;obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
    exact ⟨Finset.card_singleton _,flip v,Finset.mem_singleton_self _,by simpa only [flipTwice] using hv⟩
  · rintro ⟨hc,l,hl,h⟩
    have eq_:({l}:Cl (Fin m))=C:=Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hl) (by rw [hc,Finset.card_singleton])
    exact Finset.mem_image.mpr ⟨flip l,h,by rw [flipTwice,eq_]⟩
theorem units_ {H:(x:α)→Cl (Fin (n x))} (nv:N s n) (heart:Reader s n H):Matrix s n k (fun x=>units (H x)):=by
  let Q:=fun x=>capacity (n x) k;let row:=key s (n:=Q)
  have v:=earlierN (n:=Q) nv;have c:=column k nv
  have has:=someRow (mul v (const row 2)) (and_ c (negated (lift heart Sigma.fst (source s Q))))
  apply replace (and_ (natural (size_ v c) (const row 1)) has);intro z;rw [units_iff_row];apply and_congr_right;intro _
  constructor
  · rintro ⟨i,live,h⟩;exact ⟨_,live,h⟩
  · rintro ⟨l,h,g⟩;exact ⟨names _ l,by simpa only [Equiv.symm_apply_apply] using And.intro h g⟩
theorem left_ {F:(x:α)→Form (Fin (n x))} {c:α→ℕ} (nv:N s n) (width:∀x,widthAtMost (F x) k)
    (db:Matrix s n k F) (u:(x:α)→Code (n x) k) (ux:N s (fun x=>(u x).val)) (c_:N s c):
    Matrix s n k (fun x=>left (F x) (c x) (clause (u x))):=by
  have h:=coded nv u ux
  have r:=remaining_ nv db h c_
  have raw:Matrix s n k (fun x=>insert (clause (u x)) (remaining (F x) (c x) (clause (u x)))):=by
    apply replace (or_ (singleton_ nv h) r);intro x;simp only [Finset.mem_singleton,Finset.mem_insert]
  exact minimal_ nv raw (fun x C hit=>(Finset.mem_insert.mp hit).elim (fun eq_=>eq_ ▸ narrow _) (fun old=>width x C (Finset.mem_sdiff.mp old).1))
theorem right_ {F:(x:α)→Form (Fin (n x))} {c:α→ℕ} (nv:N s n) (kp:0<k) (width:∀x,widthAtMost (F x) k)
    (db:Matrix s n k F) (u:(x:α)→Code (n x) k) (ux:N s (fun x=>(u x).val)) (c_:N s c):
    Matrix s n k (fun x=>right (F x) (c x) (clause (u x))):=by
  have h:=coded nv u ux
  apply minimal_ nv (union_ (union_ (remaining_ nv db h c_) (petals_ nv width db h c_)) (units_ nv h))
  intro x C hit;rcases Finset.mem_union.mp hit with fb|un
  · rcases Finset.mem_union.mp fb with rem|pe
    · exact width _ _ (Finset.mem_sdiff.mp rem).1
    · obtain ⟨D,hD,rfl⟩:=Finset.mem_image.mp pe
      exact (Finset.card_le_card Finset.sdiff_subset).trans (width _ _ (Finset.mem_filter.mp hD).1)
  · obtain ⟨l,_,rfl⟩:=Finset.mem_image.mp un;simpa only [Finset.card_singleton] using kp
end Paper7.MainUniform.SparseBits
#print axioms Paper7.MainUniform.SparseBits.left_
#print axioms Paper7.MainUniform.SparseBits.right_
