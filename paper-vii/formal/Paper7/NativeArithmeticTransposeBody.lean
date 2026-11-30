import Paper7.NativeArithmeticTransposeTicks

/-! Replaying unary predecessor fields yields the executable absolute
program of the original ordered list, including its complete rectangular
constant-bit payload. No gate-count or source-index hint is supplied. -/
namespace Paper7.NativeArithmeticFile.Transpose
open WordSimulation WordSimulation.MultiTape CounterCode Stmt NativeBoolean

theorem binary_run (k : Kind) (B w G i x y N : ℕ) (os : List Bool)
    (cap : B+G≤N) (wid : w≤N) (cur : B+i≤N) (lx : x≤N) (ly : y≤N) :
    Fold.Bounded generate (budget N) (bank (state B w G i 0 0 0 0 0) os) (binaryRecord k x y)
      (bank (state B w G (i+1) 0 0 0 0 0) (os++(fromRelative w (B+i) (k.make x y)).bits (B+G))):=by
  have first_:=ticks_first B w G i 0 0 x N os
  have second_:=ticks_second B w G i x 0 y N os
  simp only [Nat.zero_add] at first_ second_
  have last:=terminated (.finish k) (.binary k) rfl B w G i x y 1 N os cap wid cur lx ly le_rfl
  exact (first_.append (divider_body B w G i x N os)).append (second_.append last)

theorem record_run (p : Op) (B w G i N : ℕ) (os : List Bool)
    (cap : B+G≤N) (wid : w≤N) (cur : B+i≤N) (len : (NativeBoolean.record p).length≤N) :
    Fold.Bounded generate (budget N) (bank (state B w G i 0 0 0 0 0) os) (NativeBoolean.record p)
      (bank (state B w G (i+1) 0 0 0 0 0) (os++(fromRelative w (B+i) p).bits (B+G))):=by
  cases p with
  | constant b=>exact terminated (.literal b) (.literal b) rfl B w G i 0 0 0 N os cap wid cur (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  | add x y=>
    change (NativeBoolean.record (Kind.add.make x y)).length≤N at len
    rw [record_size] at len
    exact binary_run .add B w G i x y N os cap wid cur (by omega) (by omega)
  | sub x y=>
    change (NativeBoolean.record (Kind.sub.make x y)).length≤N at len
    rw [record_size] at len
    exact binary_run .sub B w G i x y N os cap wid cur (by omega) (by omega)
  | mul x y=>
    change (NativeBoolean.record (Kind.mul.make x y)).length≤N at len
    rw [record_size] at len
    exact binary_run .mul B w G i x y N os cap wid cur (by omega) (by omega)

theorem body_run (ps : List Op) (B w G i N : ℕ) (os : List Bool)
    (cap : B+G≤N) (wid : w≤N) (remaining : i+ps.length≤G) (len : (NativeBoolean.file ps).length≤N) :
    Fold.Bounded generate (budget N) (bank (state B w G i 0 0 0 0 0) os) (NativeBoolean.file ps)
      (bank (state B w G (i+ps.length) 0 0 0 0 0) (os++NativeArithmeticFile.file (B+G) (absolute w (B+i) ps))):=by
  induction ps generalizing i os with
  | nil=>simpa only [List.length_nil,Nat.add_zero,absolute,NativeArithmeticFile.file,List.flatMap_nil,List.append_nil] using Fold.empty_pass generate (budget N) (bank (state B w G i 0 0 0 0 0) os)
  | cons p ps ih=>
    have length_ : (NativeBoolean.record p).length+(NativeBoolean.file ps).length≤N:=by
      change (NativeBoolean.record p++NativeBoolean.file ps).length≤N at len;simpa only [List.length_append] using len
    have end_:=record_run p B w G i N os cap wid (by omega) (by omega)
    let more:=os++(fromRelative w (B+i) p).bits (B+G)
    have tail:=ih (i+1) more (by simp only [List.length_cons] at remaining;omega) (by omega)
    have whole:=end_.append tail
    simpa only [more,NativeBoolean.file,List.flatMap_cons,NativeArithmeticFile.file,absolute,List.append_assoc,List.length_cons,
      show i+1+ps.length=i+(ps.length+1) from by omega,Nat.add_assoc B] using whole

def radius (D : Description):=20*(D.write.length+1)
theorem bounds (D : Description) :
    18*(D.inputs+1)+D.body.length≤radius D ∧ D.precision≤radius D ∧ (NativeBoolean.file D.body).length≤radius D:=by
  have len : D.write.length=D.inputs+1+(D.precision+1)+(NativeBoolean.file D.body).length:=by simp [Description.write,numeral];omega
  have g:=contains_ops D.body;unfold radius;omega

theorem full_replay (D : Description) :
    let B:=18*(D.inputs+1)
    let G:=D.body.length
    Fold.Bounded generate (budget (radius D)) (bank (measuring (D.inputs+1) D.precision G 1 1) []) D.write
      (bank (state B D.precision G G 0 0 0 0 0) (NativeArithmeticFile.file (B+G) (absolute D.precision B D.body))):=by
  let B:=18*(D.inputs+1)
  let G:=D.body.length
  obtain ⟨cap,wid,size⟩:=bounds D
  have pre:=headers_run B D.precision G D.inputs (radius D) []
  have post:=body_run D.body B D.precision G 0 (radius D) [] cap wid (by simp [G]) size
  simp only [Nat.zero_add,Nat.add_zero,List.nil_append] at post
  exact pre.append post

end Paper7.NativeArithmeticFile.Transpose
#print axioms Paper7.NativeArithmeticFile.Transpose.full_replay
