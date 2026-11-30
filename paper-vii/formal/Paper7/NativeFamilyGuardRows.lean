import Paper7.NativeFamilyAddressBounds

/-! Conditional execution is performed by actual Boolean gates.
A retained flag and two scratch cells protect the original RAM state,
including when the original program overwrites its input flag. -/
namespace Paper7.NativeFamilyGuard
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def step (cap:ℕ) (r:Row):List Row:=
  [gate r.first r.second (cap+1) (truth r.lut),
   gate (cap+1) cap (cap+1) (· && ·),
   gate r.dst cap (cap+2) (fun x h=>x && !h),
   gate (cap+1) (cap+2) r.dst (· || ·)]

theorem step_flag (cap:ℕ) (r:Row) (m:ℤ→Bool) (inside:r.dst<cap):
    rows 0 m (step cap r) cap=m cap:=by
  simp (disch:=omega) [step,rows,gate_value,if_neg]

theorem raw_value (r:Row) (m:ℤ→Bool) (j:ℕ):
    writeRow 0 m r j=if j=r.dst then truth r.lut (m r.first) (m r.second) else m j:=by
  simp [writeRow,Function.update_apply]

theorem step_value (cap:ℕ) (r:Row) (m:ℤ→Bool)
    (inside:r.first<cap ∧ r.second<cap ∧ r.dst<cap) (j:ℕ) (hj:j<cap):
    rows 0 m (step cap r) j=if m cap then writeRow 0 m r j else m j:=by
  rw [raw_value]
  by_cases hit:j=r.dst
  · subst j
    cases flag:m cap <;>
      simp (disch:=omega) [step,rows,gate_value,flag,if_neg]
  · simp (disch:=omega) [step,rows,gate_value,hit,if_neg]

theorem write_agrees (cap:ℕ) (r:Row) (m ref_:ℤ→Bool)
    (inside:r.first<cap ∧ r.second<cap ∧ r.dst<cap)
    (same:∀j:ℕ,j<cap → m j=ref_ j) (j:ℕ) (hj:j<cap):
    writeRow 0 m r j=writeRow 0 ref_ r j:=by
  simp only [writeRow,zero_add,Function.update_apply,same r.first inside.1,
    same r.second inside.2.1,same j hj]

def body (cap:ℕ) (rs:List Row):List Row:=rs.flatMap (step cap)

theorem off (cap:ℕ) (rs:List Row) (m:ℤ→Bool) (inside:Inside cap rs) (flag:m cap=false):
    ∀j:ℕ,j<cap → rows 0 m (body cap rs) j=m j:=by
  induction rs generalizing m with
  | nil=>intro j hj;rfl
  | cons r rs ih=>
    let next_:=rows 0 m (step cap r)
    have one:=inside r List.mem_cons_self
    have rest:Inside cap rs:=fun a ha=>inside a (List.mem_cons_of_mem r ha)
    have nextflag:next_ cap=false:=(step_flag cap r m one.2.2).trans flag
    intro j hj
    change rows 0 m (step cap r++body cap rs) j=m j
    rw [rows_append,ih next_ rest nextflag j hj]
    change rows 0 m (step cap r) j=m j
    rw [step_value cap r m one j hj,flag]
    rfl

theorem on (cap:ℕ) (rs:List Row) (m ref_:ℤ→Bool)
    (inside:Inside cap rs) (same:∀j:ℕ,j<cap → m j=ref_ j) (flag:m cap=true):
    ∀j:ℕ,j<cap → rows 0 m (body cap rs) j=rows 0 ref_ rs j:=by
  induction rs generalizing m ref_ with
  | nil=>exact same
  | cons r rs ih=>
    let next_:=rows 0 m (step cap r)
    have one:=inside r List.mem_cons_self
    have rest:Inside cap rs:=fun a ha=>inside a (List.mem_cons_of_mem r ha)
    have nextflag:next_ cap=true:=(step_flag cap r m one.2.2).trans flag
    have nextsame:∀j:ℕ,j<cap → next_ j=writeRow 0 ref_ r j:=by
      intro j hj
      change rows 0 m (step cap r) j=writeRow 0 ref_ r j
      rw [step_value cap r m one j hj,flag]
      exact write_agrees cap r m ref_ one same j hj
    intro j hj
    change rows 0 m (step cap r++body cap rs) j=rows 0 (writeRow 0 ref_ r) rs j
    rw [rows_append]
    exact ih next_ (writeRow 0 ref_ r) rest nextsame nextflag j hj

def code (cap flag:ℕ) (rs:List Row):List Row:=
  gate flag flag cap (fun x _=>x)::body cap rs

theorem value (cap flag:ℕ) (rs:List Row) (m:ℤ→Bool) (inside:Inside cap rs)
    (j:ℕ) (hj:j<cap):
    rows 0 m (code cap flag rs) j=if m flag then rows 0 m rs j else m j:=by
  let start:=writeRow 0 m (gate flag flag cap (fun x _=>x))
  have saved:∀i:ℕ,i<cap → start i=m i:=by
    intro i hi
    simp only [start,gate_value,if_neg (by omega : (i:ℤ)≠cap)]
  have fresh:start cap=m flag:=by simp [start,gate_value]
  change rows 0 start (body cap rs) j=_
  cases flagbit:m flag
  · change rows 0 start (body cap rs) j=m j
    exact (off cap rs start inside (fresh.trans flagbit) j hj).trans (saved j hj)
  · change rows 0 start (body cap rs) j=rows 0 m rs j
    exact on cap rs start m inside saved (fresh.trans flagbit) j hj

#print axioms value
end Paper7.NativeFamilyGuard
