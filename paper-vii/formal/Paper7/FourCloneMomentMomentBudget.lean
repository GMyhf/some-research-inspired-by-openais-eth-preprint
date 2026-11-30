import Paper7.FourCloneMomentPortBudget
import Paper7.FourCloneMomentTileSize

/-! Bounds on actual input-dependent integer reads. Every marginal
numerator with a Boolean probe is at most its own true baseline.
The distinct labels of the real tile lie below L/2. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open NativeNetwork NativePackets ModeLabels
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a B r:ℕ} (F:Packing (network G regular R σ) a B)
    (O:Ownership F 0 r) (s:Symbols B r)
theorem marked_le (g:Fin r) (v:OldColumns.Old F O g) (e:OldColumns.Port v.val):Columns.marked
    (natWeight G regular σ F O g) v (fun bits=>(bits e).toNat)≤baseNat G regular σ F O g:=by
  let w:=natWeight G regular σ F O g
  rw [baseNat,←Finset.mul_prod_erase Finset.univ (Columns.mass w) (Finset.mem_univ v)]
  change Columns.numerator w v _*_≤_
  apply Nat.mul_le_mul_right;apply Finset.sum_le_sum;intro x _
  cases h:x e <;>simp [h]
theorem moment_fit (live:0<a) (k:Fin B) (u:Tile 0) (b:ℕ):momentNat G regular σ F O s k u b≤
    baseNat G regular σ F O (src s k u)*(2^a)^(b+1):=by
  let z:=baseNat G regular σ F O (src s k u)
  let g:=src s k u;let L:=2^a
  have half:2^(a-1)≤2^a:=Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have bound(j:Fin (O.tiles.cols k g u)):O.tiles.indices k g u j≤L:=
    ((Mode.within O.tiles k g u j live).le).trans half
  have ports:O.tiles.cols k g u≤L:=(Mode.tile_size O.tiles k g u live).trans half
  unfold momentNat
  calc _≤∑_j:Fin (O.tiles.cols k g u),L^b*z:=by
         apply Finset.sum_le_sum;intro j _;apply Nat.mul_le_mul (Nat.pow_le_pow_left (bound j) b)
         exact marked_le G regular σ F O g _ _
       _≤_:=by
         simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
         change _≤z*L^(b+1)
         calc _≤L*(L^b*z):=Nat.mul_le_mul_right _ ports
              _=_:=by ring
theorem actual_bits (live:0<a) (cert:B*2^a≤3*Fintype.card (Wire G)) (k:Fin B) (u:Tile 0) (b:ℕ) (order:b+1≤2^a):
    baseNat G regular σ F O (src s k u)≤2^(7*Fintype.card (Wire G)) ∧
    momentNat G regular σ F O s k u b≤2^(7*Fintype.card (Wire G)+2^a*((2^a).log2+1)):=by
  have volume:2^a*B≤3*Fintype.card (Wire G):=(Nat.mul_comm ..).trans_le cert
  have first:=Bounds.baseline (baseline_fit G regular σ F O (src s k u)) volume
  exact ⟨first,Bounds.moment first (moment_fit G regular σ F O s live k u b) order⟩
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.actual_bits
