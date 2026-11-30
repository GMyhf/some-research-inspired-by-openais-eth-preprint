import Paper7.PermissionBareVacantProgram

/-! Both vacancy tables and both full prefix-rank tables coexist after
one fixed run on the same source and first-fit bank. All bits of the
first table survive execution of the second. -/
namespace Paper7.PermissionBareVacantProgram
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open PermissionExposedMeasuredLayout PermissionExposedFirstFit PermissionExposedPackingBits
open PermissionBareVacantRows PermissionBareLayoutContinuation DNNF.Explicit.NativeLayout

def Atlas (b n:Term 7) (v:Fin 7→ℕ) (out:ℤ→Bool) (flags:ℕ→Bool):Prop:=
  (∀i<n.eval v,out (b.eval v+i:ℕ)=flags i) ∧ ∀i≤n.eval v,∀j≤n.eval v,
    out (PermissionExposedShiftMachine.spot ((PermissionBarePrefixMachine.gridA b n).eval v) (n.eval v+1) i j)=
      decide (j=PermissionExposedCompactRank.rank flags i)

theorem frozen {q:ℕ} [NeZero q] (R K A:ℕ) (es:ℕ→Pair q) {m next_:ℤ→Bool} (h:returned R K A es m)
    (same:agree (A+cells K q R) next_ m):returned R K A es next_:=by
  constructor
  · intro i hi b hb c t ht
    exact (same _ (Nat.add_lt_add_left (slot_inside K q R i b c.val t hi hb c.isLt ht) A)).trans (h.1 i hi b hb c t ht)
  · intro i hi c s
    exact (same _ (Nat.add_lt_add_left (port_inside K q R i c s hi) A)).trans (h.2 i hi c s)

theorem atlas_congr (b n:Term 7) (v:Fin 7→ℕ) (f:ℕ→Bool) (m z:ℤ→Bool)
    (agree_:agree ((end_ b n).eval v) z m) (ok:Atlas b n v m f):Atlas b n v z f:=by
  have lo_:=grid_after b n v;have top_:=span_ b n v
  constructor
  · intro i hi;exact (agree_ _ (by omega)).trans (ok.1 i hi)
  · intro i hi j hj;exact (agree_ _ (inside b n v i j hi hj)).trans (ok.2 i hi j hj)

theorem main {q:ℕ} [NeZero q] (v:Fin 7→ℕ) (m:ℤ→Bool) (es:ℕ→Pair q) (qq:bins.eval v=q)
    (bank:returned (slots.eval v) (count.eval v) (start.eval v) es m):
    let R:=slots.eval v;let K:=count.eval v;let out:=rows 0 m (code.rows v)
    Atlas after_ n₀ v out (vacant R K es R) ∧ Atlas second n₁ v out (vacant R K es (R+R)) ∧ agree (after_.eval v) out m:=by
  let R:=slots.eval v;let K:=count.eval v;let A:=start.eval v
  let mem:=rows 0 m ((program start count bins slots slots after_).rows v)
  let out:=rows 0 mem ((program start count bins slots doubled second).rows v)
  have base:after_.eval v=A+cells K q R:=by simp only [after_,Term.plus,Term.times_value,Term.eval,Bin.eval,qq,cells];rfl
  have diff:after_.eval v<second.eval v:=by
    have lo_:=grid_after after_ n₀ v;have endv:=span_ after_ n₀ v
    change _<(end_ after_ n₀).eval v;omega
  obtain ⟨old,first_,ranks⟩:=executed start count bins slots slots after_ v m q es qq bank base.ge
  have b₁:returned R K A es mem:=frozen R K A es bank (base ▸ old)
  obtain ⟨save,flags_,ranks'⟩:=executed start count bins slots doubled second v mem q es qq b₁ (base ▸ diff.le)
  have ok:Atlas after_ n₀ v mem (vacant R K es R):=⟨first_,ranks⟩
  simp only [code,Family.rows,rows_append]
  exact ⟨atlas_congr after_ n₀ v _ mem out save ok,⟨flags_,ranks'⟩,fun i hi=>(save i (hi.trans diff)).trans (old i hi)⟩

end Paper7.PermissionBareVacantProgram
#print axioms Paper7.PermissionBareVacantProgram.main
