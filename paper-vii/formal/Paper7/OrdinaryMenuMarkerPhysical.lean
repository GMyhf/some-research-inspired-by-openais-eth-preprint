import Paper7.FinitePrecisionMenuPowers
import Paper7.AlgebraForcedHost
/-! Each added marker is a new single wire, with the same Boolean literal
on its two unary endpoints. Nonzero retained tensors force the two genuine
port assignments. These implications precede every child-mode sum. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers
open scoped Classical BigOperators
open NativeNetwork NativePackets NativeTiles NativeCauchy ModeLabels SelectedRows SourceHost
variable {R:Type} [CommRing R] {n:ℕ}
def unary (R:Type) [CommRing R] (bits:Fin n→Bool):Net R where
  E:=Fin n
  V:=Fin n
  W:=Fin n
  eFinite:=inferInstance
  vFinite:=inferInstance
  wFinite:=inferInstance
  left:=id
  right:=id
  lval i x:=if x i=bits i then 1 else 0
  rval i x:=if x i=bits i then 1 else 0
  llocal i x y h:=by rw [h i rfl]
  rlocal i x y h:=by rw [h i rfl]
theorem literal_value (bits:Fin n→Bool):contraction (unary R bits)=1:=by
  letI : DecidableEq (Fin n):=fun p q=>Classical.propDecidable (p=q)
  unfold contraction;change (∑x:Fin n→Bool,(∏v:Fin n,if x v=bits v then (1:R) else 0)*∏w:Fin n,if x w=bits w then (1:R) else 0)=1
  rw [Finset.sum_eq_single bits]
  · simp
  · intro x _ ne
    obtain ⟨i,off⟩:=Function.ne_iff.mp ne
    have zer:(∏v:Fin n,if x v=bits v then (1:R) else 0)=0:=Finset.prod_eq_zero (Finset.mem_univ i) (if_neg off)
    change (∏v:Fin n,if x v=bits v then (1:R) else 0)*_=0;rw [zer,zero_mul]
  · simp
abbrev host (N:Net R) (bits:Fin n→Bool):=disjoint N (unary R bits)
theorem original (N:Net R) (bits:Fin n→Bool):contraction (host N bits)=contraction N:=by rw [host,disjoint_value,literal_value,mul_one]
variable {a B d r m:ℕ} (N:Net R) (bits:Fin n→Bool) (F:Packing (host N bits) a B) (O:Ownership F d r)
local notation "L" => O.tiles
local notation "old" => inherited L (retainedRow F O) (retainedCol F O)

theorem left_forced {g:Fin r} {p:Fin B} {i:Fin (O.tiles.rows p g)} (X:Bits L g) (nz:old g X≠0)
    (j:Fin n) (eq_:F.rowWire ⟨p,O.tiles.rowAt p ⟨g,i⟩⟩=.inr j):X.1 p i=bits j:=by
  have own:O.rg (.inr j)=g:=by simpa only [eq_] using O.row_in p g i
  have exists_:retainedRow F O g X.1≠0:=left_ne_zero_of_mul nz
  let k:{v:(host N bits).V//O.rg v=g}:=⟨.inr j,own⟩
  have yes:(host N bits).lval k.val (rowEmbed F O g X.1)≠0:=fun fail=>exists_ (Finset.prod_eq_zero (Finset.mem_univ k) fail)
  have spin:=row_physical F O g X.1 p i;rw [eq_] at spin
  change (if rowEmbed F O g X.1 (.inr j)=bits j then (1:R) else 0)≠0 at yes
  by_contra h;exact yes (if_neg (fun eq=>h (spin.symm.trans eq)))
theorem right_forced {g:Fin r} {p:Fin B} {u:ModeLabels.Tile d} {i:Fin (O.tiles.cols p g u)}
    (X:Bits L g) (nz:old g X≠0) (j:Fin n) (eq_:F.colWire ⟨p,O.tiles.colAt p ⟨g,u,i⟩⟩=.inr j):X.2 p u i=bits j:=by
  have own:O.cg (.inr j)=g:=by simpa only [eq_] using O.col_in p g u i
  have exists_:retainedCol F O g X.2≠0:=right_ne_zero_of_mul nz
  let k:{v:(host N bits).W//O.cg v=g}:=⟨.inr j,own⟩
  have yes:(host N bits).rval k.val (colEmbed F O g X.2)≠0:=fun fail=>exists_ (Finset.prod_eq_zero (Finset.mem_univ k) fail)
  have spin:=col_physical F O g X.2 p u i;rw [eq_] at spin
  change (if colEmbed F O g X.2 (.inr j)=bits j then (1:R) else 0)≠0 at yes
  by_contra h;exact yes (if_neg (fun eq=>h (spin.symm.trans eq)))

variable (t:FinitePrecision.Word (a+1)) (g:Fin r)
abbrev Position {G:Layout a B} (tiles:TileMap G d r) (sym:Fin r):=(p:Fin B)×Fin (tiles.rows p sym)
def bad (v:Position O.tiles g):Prop:=
  (∃j,F.rowWire ⟨v.1,O.tiles.rowAt v.1 ⟨g,v.2⟩⟩=.inr j ∧ bits j=true) ∧
    ∀w:SelectedRows.Cols L v.1 g,MenuRows.Hit L t v.1 g v.2 w→
      ∃j,F.colWire ⟨v.1,O.tiles.colAt v.1 ⟨g,w.1,w.2⟩⟩=.inr j ∧ bits j=false

theorem mismatch (X:Bits L g) (nz:old g X≠0) (v:Position O.tiles g) (h:bad N bits F O t g v):
    MenuRows.mistake L t v.1 g (SelectedRows.packetBits L g X v.1) v.2=1:=by
  obtain ⟨⟨j,idx,high⟩,stop_⟩:=h
  have row_:= (left_forced N bits F O X nz j idx).trans high
  have low:MenuRows.shifted L t v.1 g v.2 (SelectedRows.packetBits L g X v.1).2=false:=by
    classical
    unfold MenuRows.shifted;apply decide_eq_false
    rintro ⟨w,hit,yes⟩;obtain ⟨j,e,zero⟩:=stop_ w hit
    have q:=(right_forced N bits F O X nz j e).trans zero
    exact Bool.false_ne_true (q.symm.trans yes)
  change (if X.1 v.1 v.2=_ then 0 else 1)=1;rw [row_,low];rfl

theorem returns (s:Symbols B r) (small:d<a) (z:R) (φ:TruncatedProbeMenu.Base→+*R) (lab:Printed L s) (active:Active d t)
    (β:Address s d m):
    (2:R)^(Finset.univ.filter (bad N bits F O t g)).card∣contraction (SelectedRecurrence.childNet s small t z F O β g):=by
  rw [SelectedRecurrence.child_value]
  apply MenuRows.group_power L s small t z φ lab active old β g
  intro X nz
  let all_:Finset (Position O.tiles g):=Finset.univ.filter (bad N bits F O t g)
  let f:=fun v:Position O.tiles g=>MenuRows.mistake L t v.1 g (SelectedRows.packetBits L g X v.1) v.2
  have selected:(∑v∈all_,f v)=all_.card:=by
    rw [Finset.sum_congr rfl (fun j hj=>mismatch N bits F O t g X nz j (Finset.mem_filter.mp hj).2)];simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id];rfl
  have sum_:=Finset.sum_le_sum_of_subset_of_nonneg (t:=Finset.univ) (f:=f) (Finset.subset_univ all_) (fun _ _ _=>Nat.zero_le _)
  rw [selected,Fintype.sum_sigma] at sum_;exact sum_
end Paper7.OrdinaryMenuMarkers
#print axioms Paper7.OrdinaryMenuMarkers.returns
