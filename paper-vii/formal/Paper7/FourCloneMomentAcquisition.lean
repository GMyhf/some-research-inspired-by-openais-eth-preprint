import Paper7.FourCloneMomentArithmetic
import Paper7.FourCloneMomentPaperSize

/-! A direct indexed evaluator of each individual requested child.
It scans the at most 4096 Boolean table entries per vertex; the
unoptimized version forms a separate original-column product per
requested real port. Each value and each charged loop is retained. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open FinitePrecision NativeNetwork NativePackets Arithmetic DenseIndexed ModeLabels
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a B r:ℕ} (F:Packing (network G regular R σ) a B)
    (O:Ownership F 0 r) (g:Fin r) (p:ℕ)
def massCode (v:OldColumns.Old F O g):Paid (Word p):=
  fold false Finset.univ (localCode G regular σ F O g p v)
def numCode (v:OldColumns.Old F O g) (e:OldColumns.Port v.val):Paid (Word p):=
  fold false Finset.univ (fun bits=>multiply (localCode G regular σ F O g p v bits) (load ((bits e).toNat:Word p)))
def baseCode:Paid (Word p):=fold true Finset.univ (massCode G regular σ F O g p)
def markCode (v:OldColumns.Old F O g) (e:OldColumns.Port v.val):Paid (Word p):=multiply
  (numCode G regular σ F O g p v e) (fold true (Finset.univ.erase v) (massCode G regular σ F O g p))
theorem mass_val (v:OldColumns.Old F O g):(massCode G regular σ F O g p v).val=((Columns.mass (natWeight G regular σ F O g) v:ℕ):Word p):=by
  unfold massCode Columns.mass;rw [val_sum,Nat.cast_sum];exact Finset.sum_congr rfl (fun _ _=>local_value ..)
theorem num_val (v:OldColumns.Old F O g) (e:OldColumns.Port v.val):(numCode G regular σ F O g p v e).val=
    ((Columns.numerator (natWeight G regular σ F O g) v (fun bits=>(bits e).toNat):ℕ):Word p):=by
  unfold numCode Columns.numerator;rw [val_sum,Nat.cast_sum];apply Finset.sum_congr rfl;intro bits _;rw [Nat.cast_mul,multiply,load,local_value]
theorem base_val:(baseCode G regular σ F O g p).val=(baseNat G regular σ F O g:Word p):=by
  unfold baseCode baseNat;rw [val_prod,Nat.cast_prod];exact Finset.prod_congr rfl (fun _ _=>mass_val ..)
theorem mark_val (v:OldColumns.Old F O g) (e:OldColumns.Port v.val):(markCode G regular σ F O g p v e).val=
    ((Columns.marked (natWeight G regular σ F O g) v (fun bits=>(bits e).toNat):ℕ):Word p):=by
  simp only [markCode,Columns.marked,multiply,num_val,val_prod,mass_val,Nat.cast_mul,Nat.cast_prod]
theorem mass_ops (v:OldColumns.Old F O g):(massCode G regular σ F O g p v).ops≤114689:=by
  apply (cost false Finset.univ _ 27 (local_visits G regular σ F O g p v)).trans
  simp only [Finset.card_univ];have h:=truth_entries (R:=R) G regular σ v.val;omega
theorem num_ops (v:OldColumns.Old F O g) (e:OldColumns.Port v.val):(numCode G regular σ F O g p v e).ops≤122881:=by
  refine (cost false Finset.univ _ 29 ?_).trans ?_
  · intro bits;change (localCode G regular σ F O g p v bits).ops+1+1≤29
    have h:=local_visits G regular σ F O g p v bits;omega
  · simp only [Finset.card_univ];have h:=truth_entries (R:=R) G regular σ v.val;omega
theorem group_bound:Fintype.card (OldColumns.Old F O g)≤Fintype.card (Wire G):=by
  have h:=original_numbers G regular;have subset:Fintype.card (OldColumns.Old F O g) ≤ inputSize G:=Fintype.card_subtype_le _
  omega
theorem base_ops:(baseCode G regular σ F O g p).ops≤1+Fintype.card (Wire G)*114690:=by
  apply (cost true Finset.univ _ 114689 (mass_ops G regular σ F O g p)).trans
  simp only [Finset.card_univ];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (group_bound G regular σ F O g)) _
theorem mark_ops (v:OldColumns.Old F O g) (e:OldColumns.Port v.val):
    (markCode G regular σ F O g p v e).ops≤122883+Fintype.card (Wire G)*114690:=by
  have norm:=num_ops G regular σ F O g p v e
  have outer:=cost true (Finset.univ.erase v) (massCode G regular σ F O g p) 114689 (mass_ops G regular σ F O g p)
  have size:(Finset.univ.erase v).card≤Fintype.card (Wire G):=(Finset.card_le_univ _).trans (group_bound G regular σ F O g)
  change (numCode G regular σ F O g p v e).ops+(fold true (Finset.univ.erase v) (massCode G regular σ F O g p)).ops+1≤_
  omega
variable (s:Symbols B r)
def momentCode (k:Fin B) (u:Tile 0) (b:ℕ):Paid (Word p):=
  let g:=src s k u;fold false Finset.univ (fun j:Fin (O.tiles.cols k g u)=>
    let z:=atPort G regular σ F O k g u j
    multiply (power_ (O.tiles.indices k g u j:Word p) b) (markCode G regular σ F O g p z.1 z.2))
theorem moment_val (k:Fin B) (u:Tile 0) (b:ℕ):
    (momentCode G regular σ F O p s k u b).val=(momentNat G regular σ F O s k u b:Word p):=by
  unfold momentCode momentNat;rw [val_sum,Nat.cast_sum];apply Finset.sum_congr rfl;intro j _;rw [Nat.cast_mul,Nat.cast_pow,multiply,power_val,mark_val]
theorem moment_ops (live:0<a) (k:Fin B) (u:Tile 0) (b:ℕ):
    (momentCode G regular σ F O p s k u b).ops≤1+2^a*(122886+b+Fintype.card (Wire G)*114690):=by
  let g:=src s k u
  refine (cost false Finset.univ _ (122885+b+Fintype.card (Wire G)*114690) ?_).trans ?_
  · intro j
    let z:=atPort G regular σ F O k g u j
    change (power_ (O.tiles.indices k g u j:Word p) b).ops+(markCode G regular σ F O g p z.1 z.2).ops+1≤_
    rw [power_cost];have h:=mark_ops G regular σ F O g p z.1 z.2;omega
  · simp only [Finset.card_univ,Fintype.card_fin]
    apply Nat.add_le_add_left;have cards:=Mode.tile_size O.tiles k g u live
    apply (Nat.mul_le_mul_right _ (cards.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le a 1)))).trans
    apply Nat.mul_le_mul_left;omega
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.moment_val
#print axioms Paper7.FourCloneMoment.CNF.moment_ops
