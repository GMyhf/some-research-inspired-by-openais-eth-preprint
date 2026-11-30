import Paper7.DegreeThreePlaneSwapTile
import Paper7.DegreeThreePlaneCrossings

/-! Identify every port and inner edge of the swap patch with its
literal occurrence in the previously verified eight-port figure-eight
graph, including the proper cut point on all sixteen traversed rails. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.SwapTile
open Numeric
def interior (p:Point):Prop:=16<p.1 ∧ p.1<64 ∧ 10<p.2 ∧ p.2<90
instance (p:Point):Decidable (interior p):=by unfold interior;infer_instance
def outside (a b:Point):Prop:=(high a b).1≤16 ∨ 64≤(low a b).1 ∨ (high a b).2≤10 ∨ 90≤(low a b).2
instance (a b:Point):Decidable (outside a b):=by unfold outside;infer_instance
def numer (i:ℕ):ℕ:=
  (if i<8 then (if i<4 then (if i<2 then (if i<1 then 1 else 1) else (if i<3 then 1 else 1)) else (if i<6 then (if i<5 then 1 else 1) else (if i<7 then 1 else 1))) else (if i<12 then (if i<10 then (if i<9 then 1 else 1) else (if i<11 then 1 else 1)) else (if i<14 then (if i<13 then 1 else 1) else (if i<15 then 1 else 1))))
def denom (i:ℕ):ℕ:=
  (if i<8 then (if i<4 then (if i<2 then (if i<1 then 2 else 2) else (if i<3 then 2 else 2)) else (if i<6 then (if i<5 then 2 else 2) else (if i<7 then 2 else 2))) else (if i<12 then (if i<10 then (if i<9 then 2 else 2) else (if i<11 then 2 else 2)) else (if i<14 then (if i<13 then 2 else 2) else (if i<15 then 2 else 2))))

def agreesAt (v e old:ℕ):Prop:=if v<16 then portSlot v=e ∧ ¬interior (Patch.point old) else old=oldVertex (v-16)
instance (v e old:ℕ):Decidable (agreesAt v e old):=by unfold agreesAt;infer_instance
set_option maxRecDepth 16000 in
private theorem cells:∀j:Fin 68,slot j<104 ∧ Patch.active (slot j)=true ∧
    agreesAt (graph.src j).val (slot j) (Patch.src (slot j)) ∧ agreesAt (graph.dst j).val (slot j) (Patch.dst (slot j)):=by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem complete:∀e:Fin 104,Patch.active e=true→(∃j:Fin 68,slot j=e.val) ∨
    outside (Patch.point (Patch.src e)) (Patch.point (Patch.dst e)):=by decide
set_option maxRecDepth 16000 in
private theorem inner:∀v:Fin 64,interior (Patch.point v)↔∃j:Fin 40,oldVertex j=v.val:=by decide
set_option maxRecDepth 16000 in
private theorem names:Function.Injective (fun i:Fin 68=>slot i) ∧ Function.Injective (fun i:Fin 40=>oldVertex i):=by decide
def affine (k:Fin 16) (coord:Point→ℤ):Prop:=
  let e:=portSlot k;let a:=Patch.point (Patch.src e);let b:=Patch.point (Patch.dst e)
  ((denom k:ℕ):ℤ)*coord (clip k)=((denom k:ℤ)-(numer k:ℤ))*coord a+(numer k:ℤ)*coord b
instance (k:Fin 16) (coord:Point→ℤ):Decidable (affine k coord):=by unfold affine;infer_instance
private theorem fractions:∀k:Fin 16,0<numer k ∧ numer k<denom k ∧ affine k Prod.fst ∧ affine k Prod.snd:=by decide
private theorem interpolate (n d:ℕ) (hn:0<n) (hd:n<d) (v a b:ℤ)
    (h:(d:ℤ)*v=((d:ℤ)-(n:ℤ))*a+(n:ℤ)*b):
    (v:ℝ)=(1-(n:ℝ)/d)*a+((n:ℝ)/d)*b:=by
  have pos:(0:ℝ)<d:=by exact_mod_cast hn.trans hd
  have eq:(d:ℝ)*v=((d:ℝ)-n)*a+(n:ℝ)*b:=by exact_mod_cast h
  field_simp [ne_of_gt pos];nlinarith only [eq]
theorem cut (k:Fin 16):Routes.Inside (Patch.point (Patch.src (portSlot k))) (Patch.point (Patch.dst (portSlot k))) (real (clip k)):=by
  obtain ⟨n,d,x,y⟩:=fractions k
  have hn:(0:ℝ)<numer k:=by exact_mod_cast n
  have hd:(numer k:ℝ)<denom k:=by exact_mod_cast d
  exact ⟨(numer k:ℝ)/(denom k),div_pos hn (hn.trans hd),(div_lt_one (hn.trans hd)).mpr hd,
    interpolate _ _ n d _ _ _ x,interpolate _ _ n d _ _ _ y⟩

theorem literal (j:Fin 68):
    Patch.code.active (slot j)=true ∧ agreesAt (graph.src j).val (slot j) (Patch.code.src (slot j)) ∧
        agreesAt (graph.dst j).val (slot j) (Patch.code.dst (slot j)):=by
  obtain ⟨lt_,yes,a,b⟩:=cells j
  obtain ⟨ea,eb,on_⟩:=Patch.actual_table ⟨slot j,lt_⟩
  exact ⟨on_.trans yes,ea.symm ▸ a,eb.symm ▸ b⟩
theorem all_slots (e:Fin 104) (yes:Patch.code.active e=true):
    (∃j:Fin 68,slot j=e.val) ∨ outside (Patch.point (Patch.code.src e)) (Patch.point (Patch.code.dst e)):=by
  obtain ⟨a,b,h⟩:=Patch.actual_table e;rw [a,b];exact complete e (h.symm.trans yes)
theorem inner_vertices (v:Fin 64):interior (Patch.point v)↔∃j:Fin 40,oldVertex j=v.val:=inner v
theorem unique_names:Function.Injective (fun i:Fin 68=>slot i) ∧ Function.Injective (fun i:Fin 40=>oldVertex i):=names
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.SwapTile
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.SwapTile.literal
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.SwapTile.all_slots
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.SwapTile.cut
