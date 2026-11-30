import Paper7.FinitePrecisionUniversalBits
import Paper7.FinitePrecisionBinaryPanel

/-! The public candidate number for a NAND row is computed by an actual
bounded-width binary network, including the product of the predecessor
index and the source-size parameter. -/

namespace Paper7.UniversalGenerator
open UniversalCodec BinaryPanel WordSimulation
variable {s n:ℕ}

def opcode (s:ℕ) {n:ℕ} : UniversalCodec.Code s n→BinaryPanel.Code Unit (width s)
  | .inl b=>BinaryPanel.literal _ (if b then 1 else 0)
  | .inr (.inl i)=>bind .add (BinaryPanel.literal _ 2) (BinaryPanel.literal _ (i.val:ℤ))
  | .inr (.inr (i,j))=>bind .add (bind .add (BinaryPanel.literal _ 2) (BinaryPanel.literal _ (s:ℤ)))
      (bind .add (bind .mul (BinaryPanel.literal _ (i.val:ℤ)) (BinaryPanel.literal _ (s:ℤ))) (BinaryPanel.literal _ (j.val:ℤ)))

theorem opcode_run (g:UniversalCodec.Code s n) (x:Unit→Bool) :
    (opcode s g).run x=enc (width s) (number g:ℤ) := by
  rcases g with b|(i|⟨i,j⟩)
  · cases b <;> exact literal_run ..
  · have h:=bind_run .add (BinaryPanel.literal (width s) (2:ℤ)) (BinaryPanel.literal _ (i.val:ℤ)) x (literal_run ..) (literal_run ..)
    simpa [opcode,number,arithmetic] using h
  · have h:=bind_run .add _ _ x
      (bind_run .add (BinaryPanel.literal (width s) 2) (BinaryPanel.literal _ (s:ℤ)) x (literal_run ..) (literal_run ..))
      (bind_run .add _ (BinaryPanel.literal _ (j.val:ℤ)) x
        (bind_run .mul (BinaryPanel.literal _ (i.val:ℤ)) (BinaryPanel.literal _ (s:ℤ)) x (literal_run ..) (literal_run ..)) (literal_run ..))
    simpa [opcode,number,arithmetic,add_assoc] using h

def opcodePrice (s:ℕ):=5*width s+4*gateBudget (width s)

theorem opcode_cost (g:UniversalCodec.Code s n) : (opcode s g).gates≤opcodePrice s := by
  let W:=width s
  have add (a b:BinaryPanel.Code Unit W): (bind .add a b).gates≤a.gates+b.gates+gateBudget W:=bind_cost .. 
  have mul (a b:BinaryPanel.Code Unit W): (bind .mul a b).gates≤a.gates+b.gates+gateBudget W:=bind_cost ..
  let c:=fun z:ℤ=>BinaryPanel.literal (I:=Unit) W z
  have cc (z:ℤ):(c z).gates=W:=literal_cost _
  rcases g with b|(i|⟨i,j⟩)
  · change (c _).gates≤5*W+4*gateBudget W;rw [cc];omega
  · have h:=add (c 2) (c i.val)
    change (bind .add (c 2) (c i.val)).gates≤5*W+4*gateBudget W
    rw [cc,cc] at h;omega
  · let a:=bind .add (c 2) (c s)
    let b:=bind .mul (c i.val) (c s)
    let d:=bind .add b (c j.val)
    have ha:=add (c 2) (c s);change a.gates≤_ at ha
    have hb:=mul (c i.val) (c s);change b.gates≤_ at hb
    have hd:=add b (c j.val);change d.gates≤_ at hd
    have he:=add a d
    rw [cc,cc] at ha hb;rw [cc] at hd
    change (bind .add a d).gates≤5*W+4*gateBudget W
    omega

def gateTest (g:UniversalCodec.Code s n) : BooleanExpressions.Expr (UniversalRow.Input s n)×ℕ:=
  let w:=(opcode s g).run (fun _=>false)
  readTest (width s) Sum.inl (List.ofFn w).reverse

theorem opcode_list (g:UniversalCodec.Code s n) :
    List.ofFn ((opcode s g).run (fun _=>false))=BitStream.low (width s) (number g) [] := by
  rw [opcode_run,low_list]
  congr 1;funext i
  simp only [enc,WordSimulation.bits,BitVec.ofInt_natCast,BitVec.getLsbD_ofNat,decide_eq_true i.isLt,Bool.true_and]

theorem gateTest_spec (g:UniversalCodec.Code s n) :
    gateTest g=numericTest (width s) Sum.inl (number g) := by
  rw [gateTest,opcode_list];rfl

theorem opcode_rows (s n:ℕ) : ((UniversalRow.codes s n).map (fun g=>(opcode s g).gates)).sum≤
     (2+s+n^2)*opcodePrice s := by
  rw [←UniversalRow.codes_length]
  exact UniversalRow.map_sum_le _ _ _ (fun g _=>opcode_cost g)

#print axioms gateTest_spec
#print axioms opcode_rows
end Paper7.UniversalGenerator
