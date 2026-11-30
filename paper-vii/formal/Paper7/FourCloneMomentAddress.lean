import Paper7.FinitePrecisionSelectedRecurrence

/-! These are actual screened-mode exponent functions: the power is one
on the specified original packet, source tile and order, and zero
elsewhere. In the source group their selected recurrence is the original
zero-address contraction with just that one physical measurement inserted. -/
noncomputable section
namespace Paper7.FourCloneMoment.Mode
open FinitePrecision NativePackets NativeNetwork NativeTiles NativePacketSum FiniteTiles ModeLabels SelectedRows SelectedPacket
open scoped BigOperators
variable {a B d r n:ℕ} {G:Layout a B} (L:TileMap G d r) (s:Symbols B r) (small:d<a)
    {R:Type} [CommRing R] (t:Word (a+1)) (z:R)
def singleton (k:Fin B) (tile:Tile d) (b:Fin n):Address s d n:=fun p h=>
  Finsupp.equivFunOnFinite.symm (fun v:Target s p h d n=>if p=k ∧ v.1.val=tile ∧ v.2=b then 1 else 0)
def baseline:Address s d n:=fun _ _=>0
def rows (p:Fin B) (g:Fin r) (x:PBits L p g):R:=
  ∏i,if x.1 i then localVal L s t z p g i x.2 else 1-localVal L s t z p g i x.2

theorem constant_rows (p:Fin B) (g:Fin r) (x:PBits L p g):
    MvPolynomial.coeff 0 (rowPolynomial (n:=n) L s small t z p g x)=rows L s t z p g x:=by
  change MvPolynomial.constantCoeff (rowPolynomial L s small t z p g x)=_
  simp [rowPolynomial,rows,literal,affine,apply_ite MvPolynomial.constantCoeff]

theorem zero_powers (p:Fin B) (g:Fin r) (x:PBits L p g):
    sourcePowers (R:=R) L s (baseline (n:=n) s) p g x=1:=by simp [sourcePowers,baseline]

theorem blank {k p:Fin B} {tile:Tile d} {b:Fin n} {g:Fin r} (absent:p≠k ∨ src s k tile=g):
    singleton s k tile b p g=0:=by
  ext v
  have nope:¬(p=k ∧ v.1.val=tile ∧ v.2=b):=by
    rintro ⟨rfl,at_,_⟩
    rcases absent with wrong|same
    · exact wrong rfl
    · exact v.1.property.1 (at_ ▸ same)
  simp [singleton,nope]

theorem powers {k:Fin B} (tile:Tile d) (b:Fin n) (apart:src s k tile≠dst s k tile)
    (p:Fin B) (x:PBits L p (src s k tile)):
    sourcePowers (R:=R) L s (singleton s k tile b) p (src s k tile) x=
      if p=k then measurement (R:=R) L p (src s k tile) tile b.val x.2 else 1:=by
  classical
  by_cases at_:p=k
  · subst p
    let q:=dst s k tile
    let tau:Target s k q d n:=(⟨tile,⟨apart,rfl⟩⟩,b)
    have match_ (v:Target s k q d n): v.1.val=tile ∧ v.2=b ↔ v=tau:=by
      constructor
      · rintro ⟨h,j⟩;exact Prod.ext (Subtype.ext h) j
      · rintro rfl;exact ⟨rfl,rfl⟩
    rw [if_pos rfl,sourcePowers,Finset.prod_eq_single q]
    · rw [Finset.prod_eq_single tau]
      · simp [singleton,tau]
      · intro v _ ne;simp [singleton,show ¬(v.1.val=tile ∧ v.2=b) from fun h=>ne ((match_ v).mp h)]
      · simp
    · intro h _ ne
      apply Finset.prod_eq_one;intro v _
      have diff:v.1.val≠tile:=by intro he;exact ne (v.1.property.2.symm.trans (congrArg (dst s k) he))
      simp [singleton,diff]
    · simp
  · simp [sourcePowers,singleton,at_]

theorem baseline_entry (p:Fin B) (g:Fin r) (x:PBits L p g):
    entry L s small t z (baseline (n:=n) s) p g x=rows L s t z p g x:=by
  unfold entry
  rw [zero_powers,mul_one]
  exact constant_rows L s small t z p g x

theorem source_entry (k:Fin B) (tile:Tile d) (b:Fin n) (apart:src s k tile≠dst s k tile)
    (p:Fin B) (x:PBits L p (src s k tile)):
    entry L s small t z (singleton s k tile b) p (src s k tile) x=rows L s t z p (src s k tile) x*
      (if p=k then measurement (R:=R) L p (src s k tile) tile b.val x.2 else 1):=by
  rw [entry,blank s (Or.inr rfl),constant_rows,powers L s tile b apart]

theorem native {N:Net R} (F:Packing N a B) (O:Ownership F d r) (k:Fin B) (tile:Tile d) (b:Fin n)
    (apart:src s k tile≠dst s k tile):
    let g:=src s k tile
    contraction (SelectedRecurrence.childNet s small t z F O (singleton s k tile b) g)=
      ∑X:Bits O.tiles g,inherited O.tiles (retainedRow F O) (retainedCol F O) g X*
        (∏p,rows O.tiles s t z p g (packetBits O.tiles g X p))*
        measurement O.tiles k g tile b.val (packetBits O.tiles g X k).2:=by
  dsimp only
  rw [SelectedRecurrence.child_value,SelectedPacket.value]
  apply Finset.sum_congr rfl;intro X _
  simp only [source_entry O.tiles s small t z k tile b apart,Finset.prod_mul_distrib,
    Finset.prod_ite_eq',Finset.mem_univ,if_true,mul_assoc]

end Paper7.FourCloneMoment.Mode
#print axioms Paper7.FourCloneMoment.Mode.native
