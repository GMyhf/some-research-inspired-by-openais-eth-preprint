import Paper7.FourCloneMomentDerivativeRatio
import Paper7.FourCloneMomentTargetPacket

/-! Insert the derivative into the actual numbered row of a
retained group, using the physical row bijection. All other legs
are evaluated by the real partial shift at zero. -/
noncomputable section
namespace Paper7.FourCloneMoment.MarkedRows
open FinitePrecision NativeNetwork NativePackets NativeTiles NativeCauchy SelectedRows ModeLabels MenuRows
  PersistedPorts ZeroMode PermissionUniversalVertex PermissionUniversalSoft
open scoped BigOperators Classical
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  (σ:V→Bool) {a B d r:ℕ} (F:Packing (CNF.network G reg ℚ σ) a B) (O:Ownership F d r)
  (s:Symbols B r) (live:0<a) (pr:Printed O.tiles s) (g:Fin r)
abbrev wire (p:Fin B) (i:Fin (O.tiles.rows p g)):=F.rowWire ⟨p,O.tiles.rowAt p ⟨g,i⟩⟩
abbrev read (x:ColBits O.tiles g):=rowEmbed F O g (route O.tiles (Kernel.last a) g x)
abbrev c (a:ℕ):ℚ:=Kernel.binomial a
theorem wire_inj (k p:Fin B) (i:Fin (O.tiles.rows k g)) (j:Fin (O.tiles.rows p g))
    (same:wire G reg σ F O g k i=wire G reg σ F O g p j):(⟨k,i⟩:ChildRows F O g)=⟨p,j⟩:=by
  have eq_:=F.rowWire.injective same
  have packet:k=p:=congrArg Sigma.fst eq_;subst p
  have inner:=eq_of_heq (Sigma.mk.inj_iff.mp eq_).2
  exact congrArg (Sigma.mk k) (eq_of_heq (Sigma.mk.inj_iff.mp ((O.tiles.rowAt k).injective inner)).2)
include live pr in
theorem leg (p:Fin B) (i:Fin (O.tiles.rows p g)) (y:RowBits O.tiles g) (x:ColBits O.tiles g):
    Mode.ordinaryLeg O.tiles s (Kernel.last a) (0:ℚ) p g (packetBits O.tiles g (y,x) p) i=
      kernel (c a) (y p i) (read G reg σ F O g x (wire G reg σ F O g p i)):=by
  have mat:=PermissionUniversalMatrix.right NativeCauchy.rationalMap F.P live
  unfold Mode.ordinaryLeg
  simp only [packetBits,read,wire,row_physical]
  rw [PermissionUniversalRouting.local_row O.tiles s (Kernel.last a) (0:ℚ) (c a) mat pr]
  change (if y p i then c a*bitR ℚ _ else 1-c a*bitR ℚ _)=kernel (c a) (y p i) (route O.tiles (Kernel.last a) g x p i)
  cases bit_:route O.tiles (Kernel.last a) g x p i <;>cases row_:y p i <;>simp [route] at bit_ <;>simp [bit_,kernel,bitR]
theorem exclusive (sep:Routing.separate F) (x:ColBits O.tiles g) (v:Vert F O g):
    read G reg σ F O g x (v.val,false)=false ∨ read G reg σ F O g x (v.val,true)=false:=by
  by_cases first:Routing.first F (v.val,false)
  · right;apply Routing.missing F O (e:=(v.val,true)) (g:=g) (belongs:=v.property)
    intro second;exact Bool.false_ne_true (congrArg Prod.snd (sep _ _ first second rfl))
  · left;exact Routing.missing F O first g v.property x
def rowTerm (k:Fin B) (i:Fin (O.tiles.rows k g)) (y:RowBits O.tiles g) (x:ColBits O.tiles g):ℚ:=
  (DerivativeVertex.increment (y k i)*∏j∈Finset.univ.erase i,
    Mode.ordinaryLeg O.tiles s (Kernel.last a) (0:ℚ) k g (packetBits O.tiles g (y,x) k) j)*
    ∏p∈Finset.univ.erase k,Mode.rows O.tiles s (Kernel.last a) (0:ℚ) p g (packetBits O.tiles g (y,x) p)
include live pr in
theorem all_legs (k:Fin B) (i:Fin (O.tiles.rows k g)) (y:RowBits O.tiles g) (x:ColBits O.tiles g):
    rowTerm G reg σ F O s g k i y x=∏p,∏j:Fin (O.tiles.rows p g),
      DerivativeVertex.marked G (c a) (read G reg σ F O g x) (wire G reg σ F O g k i) (wire G reg σ F O g p j) (y p j):=by
  let v:=wire G reg σ F O g k i
  let gate:=fun p (j:Fin (O.tiles.rows p g))=>DerivativeVertex.marked G (c a) (read G reg σ F O g x) v (wire G reg σ F O g p j) (y p j)
  let base:=fun p (j:Fin (O.tiles.rows p g))=>Mode.ordinaryLeg O.tiles s (Kernel.last a) (0:ℚ) p g (packetBits O.tiles g (y,x) p) j
  have skip (p:Fin B) (j:Fin (O.tiles.rows p g)) (ne:(⟨k,i⟩:ChildRows F O g)≠⟨p,j⟩):gate p j=base p j:=by
    have different:v≠wire G reg σ F O g p j:=fun h=>ne (wire_inj G reg σ F O g k p i j h)
    change DerivativeVertex.marked G (c a) (read G reg σ F O g x) v (wire G reg σ F O g p j) (y p j)=_
    exact (if_neg different).trans (leg G reg σ F O s live pr g p j y x).symm
  have on:gate k i=DerivativeVertex.increment (y k i):=if_pos rfl
  have head_:(∏j,gate k j)=DerivativeVertex.increment (y k i)*∏j∈Finset.univ.erase i,base k j:=by
    rw [←Finset.mul_prod_erase Finset.univ (gate k) (Finset.mem_univ i),on];apply congrArg₂ (·*·) rfl
    apply Finset.prod_congr rfl;intro j hj;exact skip _ _ (fun eq_=> (Finset.mem_erase.mp hj).1 (eq_of_heq (Sigma.mk.inj eq_).2).symm)
  change _=∏p,∏j,gate p j
  rw [←Finset.mul_prod_erase Finset.univ (fun p=>∏j,gate p j) (Finset.mem_univ k),head_]
  apply congrArg₂ (·*·) rfl;apply Finset.prod_congr rfl;intro p hp
  change (∏j,base p j)=∏j,gate p j
  exact Finset.prod_congr rfl (fun j _=>(skip _ _ (fun eq_=>(Finset.mem_erase.mp hp).1 (congrArg Sigma.fst eq_).symm)).symm)
include live pr in
theorem transformed (sep:Routing.separate F) (k:Fin B) (i:Fin (O.tiles.rows k g)) (x:ColBits O.tiles g):
    let e:=wire G reg σ F O g k i
    (∑y:RowBits O.tiles g,retainedRow F O g y*rowTerm G reg σ F O s g k i y x)=
      Mode.rowProduct F O g x*DerivativeVertex.correction (c a) (read G reg σ F O g x e) (read G reg σ F O g x (e.1,!e.2)):=by
  let v:Vert F O g:=(rowFiber F O g ⟨k,i⟩).1
  let e:=wire G reg σ F O g k i
  simp_rw [all_legs G reg σ F O s live pr]
  rw [DerivativeVertex.physical F O]
  exact DerivativeVertex.product_ratio G reg σ F O g v e.2 (c a) (by dsimp only [c];exact_mod_cast Kernel.binomial_sign a)
    (read G reg σ F O g x) (exclusive G reg σ F O g sep x v)
end Paper7.FourCloneMoment.MarkedRows
#print axioms Paper7.FourCloneMoment.MarkedRows.transformed
