import Paper7.FourCloneMomentCubePacket
import Paper7.FourCloneMomentFirstPorts

/-! At arbitrary native probes an unused original column bit enters
the zero-target local affine row only through an even genuine kernel
coefficient. A selected source measurement is regular after one
doubling, independently of its monomial order or padding holes. -/
noncomputable section
namespace Paper7.FourCloneMoment.Cube
open FinitePrecision NativePackets NativeCauchy NativeTiles SelectedRows SelectedPacket ModeLabels FiniteTiles NativeNetwork
open scoped Classical BigOperators
variable {I R:Type} [CommRing R] [DecidableEq I] [Fintype I]
def spin (label:Option I) (fixed:Bool) (x:I→Bool):Bool:=label.elim fixed x
omit [DecidableEq I] [Fintype I] in
theorem doubled (label:Option I) (fixed:Bool):Represented (fun x:I→Bool=>(2:R)*bitR R (spin label fixed x)):=by
  cases label with
  | none=>simpa only [spin,Option.elim] using (constant (I:=I) ((2:R)*bitR R fixed))
  | some i=>exact coordinate i
omit [DecidableEq I] [Fintype I] in
theorem coefficient_bit (label:Option I) (fixed:Bool) (c:R) (even:label.isSome=true→(2:R)∣c):
    Represented (fun x:I→Bool=>c*bitR R (spin label fixed x)):=by
  cases label with
  | none=>simpa only [spin,Option.elim] using (constant (I:=I) (c*bitR R fixed))
  | some i=>
    obtain ⟨k,eq_⟩:=even rfl
    have adj:=times (constant (I:=I) k) (coordinate (R:=R) i)
    convert adj using 1;funext x;change c*bitR R (x i)=k*(2*bitR R (x i));rw [eq_];ring
variable {a B d r:ℕ} {P:Layout a B} (L:TileMap P d r) (s:Symbols B r) (z:R)
  (tag:(p:Fin B)→Fin (P.cols p)→Option I) (base:Xbits P)
def physical (p:Fin B) (g:Fin r) (j:Cols L p g) (x:I→Bool):Bool:=
  let wire:=L.colAt p ⟨g,j.1,j.2⟩;spin (tag p wire) (base p wire) x
omit [DecidableEq I] [Fintype I] in
theorem measure (p:Fin B) (g:Fin r) (u:Tile d) (b:ℕ):
    Represented (fun x:I→Bool=>(2:R)*measurement L p g u b (fun j=>physical L tag base p g j x)):=by
  let w:=fun j:Fin (L.cols p g u)=>(L.indices p g u j:R)^b
  have each(j:Fin (L.cols p g u)):Represented (fun x:I→Bool=>w j*(2*bitR R (physical L tag base p g ⟨u,j⟩ x))):=
    times (constant _) (doubled _ _)
  have rep:=sum _ each
  apply (show (fun x:I→Bool=>∑j,w j*(2*bitR R (physical L tag base p g ⟨u,j⟩ x)))=_ from ?_) ▸ rep
  funext x;rw [measurement,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;dsimp only [w];ring
omit [DecidableEq I] [Fintype I] in
theorem value (unshifted:∀p j,(tag p j).isSome=true→(P.colSlot p j).val≠2^a-1)
    (p:Fin B) (g:Fin r) (i:Fin (L.rows p g)):
    Represented (fun x:I→Bool=>localVal L s (Kernel.last a) z p g i (fun j=>physical L tag base p g j x)):=by
  unfold localVal;apply sum;intro u;by_cases belongs:src s p u=g
  · simp only [if_pos belongs];unfold tileValue;apply sum;intro j
    let v:=L.colAt p ⟨g,u,j⟩
    let w:=L.rowAt p ⟨g,i⟩
    apply coefficient_bit (tag p v) (base p v)
    intro var_
    apply nonshifted
    intro hit
    have equality:=address_gap P w v
    rw [←hit] at equality
    have right:node (origin a) (Kernel.last a)=((2^a:ℕ):ℤ)-1:=PermissionUniversalRight.node_right
    have h:=(P.colSlot p v).isLt;have left:=(P.rowSlot p w).isLt;have pos:=Nat.two_pow_pos a
    apply unshifted p v var_;rw [right] at equality;omega
  · simp only [if_neg belongs];exact constant 0
end Paper7.FourCloneMoment.Cube
#print axioms Paper7.FourCloneMoment.Cube.value
#print axioms Paper7.FourCloneMoment.Cube.measure
