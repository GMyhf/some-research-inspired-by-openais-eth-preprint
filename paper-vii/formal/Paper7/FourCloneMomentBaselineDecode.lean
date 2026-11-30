import Paper7.FourCloneMomentRealReads

/-! The ordinary decoder divides the integer interpolation row by
the *observed* zero child and its public diagonal weight. Even
factors are divided only after the native source words are lifted
to integers. -/
noncomputable section
namespace Paper7.FourCloneMoment
open Polynomial
open scoped BigOperators Polynomial
def usingBase {d:ℕ} (coord:Fin d→ℕ) (baseline:ℤ) (background observed:Fin d→ℤ) (i:Fin d):Bool:=
  decide (interpolate coord i (fun b=>observed b-background b)/(baseline*(separator coord i).eval (coord i:ℤ))=1)
theorem use_zero_child {d:ℕ} (coord:Fin d→ℕ) (unique:Function.Injective coord) (baseline:ℤ) (positive:baseline≠0)
    (back:Fin d→ℤ) (bits:Fin d→Bool):
    usingBase coord baseline back (fun b=>raw coord baseline back (fun j=>bit (bits j)) b)=bits:=by
  funext i;unfold usingBase
  have terms (b:Fin d):raw coord baseline back (fun j=>bit (bits j)) b-back b=
      baseline*integerMoments coord (fun j=>bit (bits j)) b:=by rw [raw];ring
  have vector:interpolate coord i (fun b=>baseline*integerMoments coord (fun j=>bit (bits j)) b)=
      baseline*interpolate coord i (integerMoments coord (fun j=>bit (bits j))):=by
    unfold interpolate;rw [Finset.mul_sum];exact Finset.sum_congr rfl (fun _ _=>by ring)
  have nonzero:=mul_ne_zero positive (diagonal coord unique i)
  simp_rw [terms];rw [vector,one];cases h:bits i <;>simp [bit,nonzero]
end Paper7.FourCloneMoment
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open Polynomial FinitePrecision NativeNetwork NativePackets ModeLabels Locations
open scoped Classical BigOperators Polynomial
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {p a B r:ℕ} {f:(Word p)[X]} (hf:f.Monic) (hd:0<f.natDegree) (σ:V→Bool)
  (F:Packing (network G regular (NativeWord.Root f) σ) a B) (O:Ownership F 0 r)
  (s:Symbols B r) (live:0<a) (pr:Printed O.tiles s) (separate:Routing.separate F)
  (volume:B*2^a≤3*Fintype.card (Wire G)) (width:7*Fintype.card (Wire G)+2^a*((2^a).log2+1)<p)
include hd pr separate volume width in
theorem measured (k:Fin B) (u:Tile 0) (apart:src s k u≠dst s k u) (miss:∀v,¬Routing.last_ F (pinWire G v)):
    let t:TileKey B r:=(k,src s k u,u);let pins:=positions G regular σ F O t
    let idx:=fun j:Fin pins.card=>O.tiles.indices k t.2.1 u (enumerate pins j).val
    ∃order:Fin pins.card→Fin p,(∀i,(order i).val=i.val) ∧
      (∀j,∃q:NativeDfsBudget.Original.Screened s 0 p 1,NativeDfsBudget.Original.address s q.val=Mode.singleton s k u (order j)) ∧
      usingBase idx (NativeWord.read hf (baselineFile G regular σ F O s live t.2.1))
        (fun b=>known G regular σ F O t b.val) (fun b=>(NativeWord.read hf (singletonFile G regular σ F O s live k u (order b)):ℤ))=
        fun j=>signAt G regular σ F O t (enumerate pins j).val:=by
  let t:TileKey B r:=(k,src s k u,u);let pins:=positions G regular σ F O t
  let idx:=fun j:Fin pins.card=>O.tiles.indices k t.2.1 u (enumerate pins j).val
  let Z:ℤ:=baseNat G regular σ F O t.2.1
  let bits:=fun j:Fin pins.card=>signAt G regular σ F O t (enumerate pins j).val
  let known_:=fun b:Fin pins.card=>known G regular σ F O t b.val
  obtain ⟨order,exact_,issued,_⟩:=actual_decoder G regular hf hd σ F O s live pr separate volume width k u apart miss
  refine ⟨order,exact_,issued,?_⟩
  have raw_(b:Fin pins.card):(NativeWord.read hf (singletonFile G regular σ F O s live k u (order b)):ℤ)=raw idx Z known_ (fun j=>bit (bits j)) b:=by
    have cap:pins.card≤2^a:=by
      have h:pins.card≤2^(a-1):=by
        apply le_trans _ (Mode.tile_size O.tiles k (src s k u) u live);simpa [pins,cells,t] using Finset.card_le_univ pins
      exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    have side:(order b).val+1≤2^a:=(exact_ b).symm ▸ (b.isLt.trans_le cap)
    rw [singleton_read G regular hf hd σ F O s live pr separate volume width k u (order b) apart side,exact_ b,
      tile_identity G regular σ F O s k u miss]
    unfold raw integerMoments;rw [background_known G regular σ F O t b.val miss]
    apply congrArg₂ (·+·) rfl;apply congrArg (Z*·)
    rw [←Finset.sum_attach];exact ((enumerate pins).sum_comp (fun j:pins=>bit (signAt G regular σ F O t j.val)*(O.tiles.indices k t.2.1 u j.val:ℤ)^b.val)).symm
  change usingBase idx _ known_ _=bits
  rw [baseline_read G regular hf hd σ F O s live pr separate volume width]
  simp_rw [raw_]
  apply use_zero_child
  · exact ((O.tiles.indices k t.2.1 u).injective.comp Subtype.val_injective).comp (enumerate pins).injective
  · exact ne_of_gt (by exact_mod_cast base_positive G regular σ F O t.2.1)
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.measured
