import Paper7.PermissionBareVacancyLookup
import Paper7.PermissionBareOldSeatRelation
import Paper7.PermissionBareDegreePacking

/-! The single real continuation bank preserves the original signed
bytes along with the full first-fit and both vacancy-rank arrays. Its
frontier is itself a term in the seven internally measured fields. -/
set_option maxRecDepth 8192
namespace Paper7.PermissionBareRecordState
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open DefinitionalCNF PermissionIndexedFile PermissionDiagonalOrder PermissionExposedBucketEndpoint
open PermissionExposedFirstFit PermissionExposedRawLayoutFile PermissionExposedAutomaticLayout
open PermissionExposedMeasuredLayout PermissionExposedSourceFlags PermissionBareLayoutContinuation
open PermissionBareVacantProgram PermissionBareVacantRows PermissionBareVacancyLookup
open DNNF.Explicit.NativeLayout (returned)

def bank {n:ℕ} (F:CNF (Fin n)):=rows 0 (PermissionBareLayoutFile.bank F) (code.rows (env F))
def all (v:Fin 7→ℕ) (q:ℕ) [NeZero q] (R K:ℕ) (es:ℕ→Pair q) (m:ℤ→Bool):Prop:=
  returned R K (start.eval v) es m ∧ Table (after_.eval v) (n₀.eval v) m (vacant R K es R) ∧
    Table (second.eval v) (n₁.eval v) m (vacant R K es (R+R))

theorem sizes (v:Fin 7→ℕ):after_.eval v=PermissionBareWireReads.cut (start.eval v) (count.eval v) (bins.eval v) (slots.eval v) ∧
    n₀.eval v=(4096*bins.eval v)*(4096*bins.eval v)*slots.eval v ∧
    n₁.eval v=(4096*bins.eval v)*(4096*bins.eval v)*(slots.eval v+slots.eval v) ∧
    finish (after_.eval v) (n₀.eval v)=second.eval v ∧ finish (second.eval v) (n₁.eval v)=top.eval v:=by
  refine ⟨?_,?_,?_,(end_at after_ n₀ v).symm,(end_at second n₁ v).symm⟩
  · simp only [after_,PermissionBareWireReads.cut,cells,Term.plus,Term.eval,Bin.eval,Term.times_value]
  · simp only [n₀,amount,PermissionBareSegmentBits.shifted,Term.times_value,Term.eval]
  · simp only [n₁,amount,PermissionBareSegmentBits.shifted,Term.times_value,Term.eval,doubled,Term.plus,Bin.eval]

theorem frontiers (v:Fin 7→ℕ):after_.eval v≤second.eval v ∧ second.eval v≤top.eval v:=by
  have a:=grid_after after_ n₀ v;have b:=span_ after_ n₀ v
  have c:=grid_after second n₁ v;have d:=span_ second n₁ v
  change _≤(end_ after_ n₀).eval v ∧ _≤(end_ second n₁).eval v;omega

theorem source_before {n:ℕ} (F:CNF (Fin n)):(write F).length≤address F:=by
  let w:=extend (dim F) (total F)
  have low:=(PermissionExposedMeasuredLayout.enough limit.up (highT X.up M.up h) w)
  change _≤(baseT limit.up (highT X.up M.up h)).eval w
  apply LE.le.trans _ low
  rw [show limit.up.eval w=limit.eval (dim F) from Term.lifted ..,limit_value]
  change (write F).length≤(write F).length+_+_;omega

theorem ready {n:ℕ} (F:CNF (Fin n)) (three:∀c∈F,c.length≤3)
    (space:∀i<total F,∃c,fits (slots_ F) (state (slots_ F) (endpoint (q:=bins_ F) F) i) (endpoint (q:=bins_ F) F i) c):
    all (env F) (bins_ F) (slots_ F) (total F) (endpoint (q:=bins_ F) F) (bank F) ∧
      agree (write F).length (bank F) (NativeBinary.memory (write F)):=by
  let v:=env F;let q:=bins_ F;let R:=slots_ F;let K:=total F;let es:=endpoint (q:=q) F
  let m:=PermissionBareLayoutFile.bank F;let out:=bank F
  obtain ⟨kc,qr,rs,ad,stop⟩:=fields F
  obtain ⟨colors,ends_,signed⟩:=PermissionBareDegreePacking.with_source F space three
  have old:returned R K (address F) es m:=⟨colors,ends_⟩
  have run:returned (slots.eval v) (count.eval v) (start.eval v) es m:=by
    change returned (slots.eval (env F)) (count.eval (env F)) (start.eval (env F)) _ _;rw [rs,kc,ad];exact old
  have actual:=main v m es qr run
  change Atlas after_ n₀ (env F) out (vacant (slots.eval (env F)) (count.eval (env F)) es (slots.eval (env F))) ∧
    Atlas second n₁ (env F) out (vacant (slots.eval (env F)) (count.eval (env F)) es (slots.eval (env F)+slots.eval (env F))) ∧
    agree (after_.eval (env F)) out m at actual
  rw [rs,kc] at actual
  have save:=actual.2.2
  have back:returned R K (address F) es out:=frozen R K _ es old (stop ▸ save)
  refine ⟨⟨ad.symm ▸ back,table_ _ _ _ _ _ actual.1,table_ _ _ _ _ _ actual.2.1⟩,?_⟩
  intro i hi
  have less:i<after_.eval (env F):=by rw [stop];exact (hi.trans_le (source_before F)).trans_le (Nat.le_add_right ..)
  exact (save i less).trans (signed.1 i hi).symm

end Paper7.PermissionBareRecordState
#print axioms Paper7.PermissionBareRecordState.ready
