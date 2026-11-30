import Paper7.FourCloneMomentProbeDerivative
import Paper7.AlgebraPacketReduction
import Paper7.AlgebraSeatedWords

/-! The actual native mode commutes with a change of scalar ring at
the infinitesimal probe. Its inverse is an inverse of an explicit
unit, since the constant part of the crossing denominator is odd. -/
noncomputable section
namespace Paper7.FourCloneMoment.ProbeMaps
open FinitePrecision NativeCauchy TruncatedProbeMenu NativeNetwork NativePackets NativeTiles
  FiniteTiles ModeLabels SelectedRows SelectedPacket NativePacketSum TrivSqZeroExt
open scoped DualNumber Polynomial BigOperators Classical
variable {R S:Type} [CommRing R] [CommRing S]
def dual (f:R→+*S):DualNumber R→+*DualNumber S where
  toFun x:=⟨f x.fst,f x.snd⟩
  map_zero':=by apply TrivSqZeroExt.ext <;>simp
  map_one':=by apply TrivSqZeroExt.ext <;>simp
  map_add' _ _:=by apply TrivSqZeroExt.ext <;>simp
  map_mul' x y:=by apply TrivSqZeroExt.ext <;>change f (_)=_ <;>simp [map_add,map_mul,smul_eq_mul]
theorem dual_eps (f:R→+*S):dual f ε=ε:=by apply TrivSqZeroExt.ext <;>simp [dual]
theorem dual_inr (f:R→+*S) (v:R):dual f (inr v)=inr (f v):=by apply TrivSqZeroExt.ext <;>simp [dual]
theorem dual_inl (f:R→+*S) (v:R):dual f (inl v)=inl (f v):=by apply TrivSqZeroExt.ext <;>simp [dual]
def coeff (f:Base→+*R):Base→+*DualNumber R:=(inlHom R R).comp f
theorem mode {m:ℕ} (f:R→+*S) (κ:Base→+*R) (o t e:Word m) (ne:t≠e) (j b:ℕ):
    dual f (NativeCauchy.mode o t e j b (ε:DualNumber R))=NativeCauchy.mode o t e j b (ε:DualNumber S):=by
  have gap:IsUnit (oddGap t e:R):=by simpa only [map_intCast] using (base_odd _ (oddGap_odd ne)).map κ
  have unit_:IsUnit (deltaUnit t e (ε:DualNumber R)):=by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr;simpa [deltaUnit] using gap
  have mapped:dual f (deltaUnit t e (ε:DualNumber R))=deltaUnit t e (ε:DualNumber S):=by
    simp only [deltaUnit,map_add,map_mul,map_intCast,map_natCast,dual_eps]
  have inv:=NativeCongruence.inverse_map (dual f) _ unit_;rw [mapped] at inv
  simp only [NativeCauchy.mode,ratio,map_mul,map_pow,map_natCast,NativeReduction.kernel (dual f) (coeff κ),inv,dual_eps]
variable {a B d r n:ℕ} {P:Layout a B} (L:TileMap P d r) (s:Symbols B r) (sm:d<a) (t:Word (a+1))
theorem entries (f:R→+*S) (κ:Base→+*R) (pr:Printed L s) (live:Active d t) (β:Address s d n) (p:Fin B) (g:Fin r) (x:PBits L p g):
    dual f (entry L s sm t (ε:DualNumber R) β p g x)=entry L s sm t (ε:DualNumber S) β p g x:=by
  have row (i:Fin (L.rows p g)) (v:Target s p g d n):
      dual f (targetCoeff L s sm t (ε:DualNumber R) p g i v)=targetCoeff L s sm t (ε:DualNumber S) p g i v:=by
    have cross:=address_cross L s pr sm t live p g i v.1.val v.1.property.1
    have ne:t≠anchor L sm p g i v.1.val:=by intro eq_;apply cross;rw [eq_];simp [gap]
    exact mode f κ _ _ _ ne _ _
  have local_ (i:Fin (L.rows p g)):
      dual f (localVal L s t (ε:DualNumber R) p g i x.2)=localVal L s t (ε:DualNumber S) p g i x.2:=by
    rw [NativeReduction.localVal_map L (dual f) (coeff κ),dual_eps]
  rw [←computed_entry,←computed_entry];simp only [computed,ModeChoices.coefficient,map_mul,map_sum,map_prod,apply_ite (dual f),map_zero]
  apply congrArg₂ (·*·)
  · apply Finset.sum_congr (by ext;simp);intro choice _;split
    · apply Finset.prod_congr rfl;intro i _
      cases h:choice i with
      | none=> simp only [ModeChoices.action,apply_ite (dual f),map_sub,map_one,local_]
      | some v=> simp only [ModeChoices.action,apply_ite (dual f),map_neg,row]
    · rfl
  · simp only [sourcePowers,map_prod,apply_ite (dual f),map_pow,map_one,NativeReduction.measure_map]
variable {N:Net R} (F:Packing N a B) (O:Ownership F d r)
def packing (f:R→+*S):Packing (SourceSeats.mapNet N f) a B:=⟨F.P,F.M,F.rowWire,F.colWire,F.aligns⟩
def owns (f:R→+*S):Ownership (packing F f) d r:=⟨O.tiles,O.rg,O.cg,O.row_in,O.col_in⟩
theorem whole (f:R→+*S) (z:R) (w:S) (β:Address s d n)
    (entry_ : ∀p g x,f (entry O.tiles s sm t z β p g x)=entry O.tiles s sm t w β p g x):
    f (∏g,contraction (SelectedRecurrence.childNet s sm t z F O β g))=
      ∏g,contraction (SelectedRecurrence.childNet s sm t w (packing F f) (owns F O f) β g):=by
  rw [map_prod];apply Finset.prod_congr rfl;intro g _
  simp_rw [SelectedRecurrence.child_value,value,map_sum];apply Finset.sum_congr (by ext;simp);intro x _
  simp only [inherited,retainedRow,retainedCol,map_mul,map_prod,entry_];rfl
end Paper7.FourCloneMoment.ProbeMaps
#print axioms Paper7.FourCloneMoment.ProbeMaps.entries
#print axioms Paper7.FourCloneMoment.ProbeMaps.whole
