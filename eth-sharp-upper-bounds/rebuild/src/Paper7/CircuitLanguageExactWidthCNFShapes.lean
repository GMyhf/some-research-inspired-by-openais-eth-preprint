import Paper7.CircuitLanguageExactWidthCNFSheet

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
open CircuitEncoding SharedCircuit BitStream Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open CompactWords CompactMemory CompactOutput QuerySegments

def selectHead (N pos : Term k) (item : Slot (k+1)):Slot k:=ExactWidth.Named.chosen N (ResidueHeaders.header pos.up (last k)) item
theorem selected_head (N pos : Term k) (item : Slot (k+1)) (v : Fin k→ℕ) (m : ℤ→Bool) (a : ℕ)
    (valid:ResidueHeaders.Header m (pos.eval v) a) (small:a≤N.eval v):
    (selectHead N pos item).see v m=item.see (extend v a) m:=by
  apply ExactWidth.Named.unique_choice _ _ _ _ _ _ small;intro j _
  rw [ResidueHeaders.header_iff,Term.lifted,last_at]
  exact ⟨fun h=>WitnessShape.unique h valid,fun eq=>eq ▸ valid⟩

def widths (N w g B r j : Term k):Slot k:=
  selectWidth N w (selectWidth N.up g.up (sheet ⟨N.up.up,w.up.up,g.up.up,B.up.up,(last k).up,last (k+1)⟩ r.up.up j.up.up))
theorem width_sheet (c : Circuit (Fin w)) (N w' g B r j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) {b : ℕ}
    (H:Ready (NativeBinary.memory (source c)) m (N.eval v) b) (sz:N.eval v=(source c).length)
    (W:w'.eval v=w) (G:g.eval v=c.gates) (wide:B.eval v=Code.width w c.gates):
    (widths N w' g B r j).see v m=((rows_ c)[r.eval v]?).bind (fun row=>row[j.eval v]?):=by
  let V:=extend v (addressWidth w);let U:=extend V (addressWidth c.gates)
  have size_:=source_size c;rw [←sz] at size_
  have mem:Ready (NativeBinary.memory (source c)) m (N.up.eval V) b:=by simpa only [V,Term.lifted] using H
  rw [widths,selected_width _ _ _ v m _ H (by rw [W];omega),W]
  rw [selected_width _ _ _ V m _ mem (by rw [Term.lifted,Term.lifted,G];omega),Term.lifted,G]
  let s:Shape (k+2):=⟨N.up.up,w'.up.up,g.up.up,B.up.up,(last k).up,last (k+1)⟩
  have known:Known c s U m:=by
    refine ⟨⟨b,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;>simp only [s,U,V,Term.lifted,last_at]
    exacts [H,sz,W,G,wide]
  simpa only [U,V,Term.lifted] using sheet_slot c s r.up.up j.up.up U m known

def count (N w B r j : Term k):Slot k:=
  selectAt N ((header_ w B).plus B) B (widths N.up w.up (last k) B.up r.up j.up)
theorem count_sheet (c : Circuit (Fin w)) (N w' B r j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) {b : ℕ}
    (H:Ready (NativeBinary.memory (source c)) m (N.eval v) b) (sz:N.eval v=(source c).length)
    (W:w'.eval v=w) (wide:B.eval v=Code.width w c.gates):
    (count N w' B r j).see v m=((rows_ c)[r.eval v]?).bind (fun row=>row[j.eval v]?):=by
  have room:=Code.room w c.gates
  have size_:=source_size c;rw [←sz] at size_
  have part:= (regions c).2.2.1
  rw [count,selected_at _ _ _ _ v m H sz
    (by simpa only [header_,Term.plus,Term.eval,Bin.eval,W,wide,headerEnd] using part)
    (by rw [wide];omega) (by omega) (by rw [wide];omega)]
  simpa only [Term.lifted] using width_sheet c N.up w'.up (last k) B.up r.up j.up (extend v c.gates) m
    (by simpa only [Term.lifted] using H) (by simpa only [Term.lifted] using sz) (by simpa only [Term.lifted] using W)
    (last_at ..) (by simpa only [Term.lifted] using wide)

def cell (N r j : Term k):Slot k:=
  selectHead N (.constant 0) (selectHead N.up ((last k).plus (.constant 1))
    (count N.up.up (last k).up (last (k+1)) r.up.up j.up.up))

theorem actual_cell (c : Circuit (Fin w)) (N r j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) {b : ℕ}
    (H:Ready (NativeBinary.memory (source c)) m (N.eval v) b) (sz:N.eval v=(source c).length):
    (cell N r j).see v m=((rows_ c)[r.eval v]?).bind (fun row=>row[j.eval v]?):=by
  let B:=Code.width w c.gates;let V:=extend v w;let U:=extend V B
  have size_:=source_size c;rw [←sz] at size_
  have h:=regions c
  have w_head:=heading_at h.1 (sz ▸ H)
  have b_head:=heading_at h.2.1 (sz ▸ H)
  rw [cell,selected_head N (.constant 0) _ v m w w_head (by omega)]
  rw [selected_head N.up ((last k).plus (.constant 1)) _ V m B (by simpa only [V,Term.plus,Term.eval,Bin.eval,last_at,B] using b_head) (by rw [Term.lifted];unfold B;omega)]
  simpa only [U,V,Term.lifted] using count_sheet c N.up.up (last k).up (last (k+1)) r.up.up j.up.up U m
    (by simpa only [U,V,Term.lifted] using H) (by simpa only [U,V,Term.lifted] using sz)
    (by simp only [U,V,Term.lifted,last_at]) (last_at ..)

end Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.actual_cell

