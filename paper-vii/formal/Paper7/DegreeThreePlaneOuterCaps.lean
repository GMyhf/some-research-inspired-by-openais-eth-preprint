import Paper7.DegreeThreePlaneOuterStretch

/-! Upper and lower exterior arcs of the spanning ring. The upper
sleeve contains precisely the original three connectors in cyclic
order. Its width is uniform in the number of exchanges. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Cap

def chain (k:ℕ):Graph (Fin (k+1)) (Fin k):=⟨Fin.castSucc,Fin.succ⟩
def lower:Fin 4→Point:=![(100,100),(100,20),(1130,20),(1130,100)]
def upper:Fin 7→Point:=![(1130,0),(1130,80),(400,80),(350,80),(300,80),(100,80),(100,0)]
private theorem l:Chart (chain 3) lower 1280 100:=by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>decide
private theorem u:Chart (chain 6) upper 1280 100:=by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>decide

def spread (w:ℕ):=across (shiftPast (w-900))
private theorem total (w:ℕ) (hw:900≤w):shiftPast (w-900) 1280=(w+380:ℕ):=by
  unfold shiftPast;rw [if_neg (by decide)];omega

def lowerChart (w:ℕ) (hw:900≤w):Chart (chain 3) (spread w∘lower) (w+380) 100:=
  l.stretch (shiftPast_mono _) rfl (total w hw)

def upperChart (w:ℕ) (hw:900≤w):Chart (chain 6) (spread w∘upper) (w+380) 100:=
  u.stretch (shiftPast_mono _) rfl (total w hw)

def lowerBox (w:ℕ) (hw:900≤w):Box (w+380) 100:=(lowerChart w hw).box
def upperBox (w:ℕ) (hw:900≤w):Box (w+380) 100:=(upperChart w hw).box

theorem sleeves (w:ℕ) (hw:900≤w):spread w (lower 0)=(100,100) ∧ spread w (lower 3)=((w:ℤ)+230,100) ∧
    spread w (upper 0)=((w:ℤ)+230,0) ∧ spread w (upper 6)=(100,0):=by
  have h:shiftPast (w-900) 1130=(w:ℤ)+230:=by unfold shiftPast;rw [if_neg (by decide)];omega
  exact ⟨rfl,Prod.ext h rfl,Prod.ext h rfl,rfl⟩

def connector (i:Fin 3):Fin 7:=⟨i.val+2,by omega⟩
theorem connectors (w:ℕ) (i:Fin 3):spread w (upper (connector i))=(400-50*(i.val:ℤ),80):=by
  fin_cases i <;>rfl
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Cap
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Cap.upperBox
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Cap.sleeves
