import Paper7.PermissionBareVacantRun

/-! One ordinary binary transducer reads the original signed file,
writes both full vacancy maps and their cumulative ranks, and halts
with its output head at zero. No dimension or allocation seed is given. -/
namespace Paper7.PermissionBareVacantProgram
open DefinitionalCNF PermissionIndexedFile PermissionDiagonalOrder PermissionExposedBucketEndpoint PermissionExposedFirstFit
open PermissionExposedRawLayoutFile PermissionExposedAutomaticLayout PermissionExposedMeasuredLayout
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open PermissionBareVacantRows PermissionBareLayoutContinuation DNNF.Explicit.NativeLayout
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
    PrintsWithin D o f (fun l=>A*(l+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)),n≤(write F).length → (∀c∈F,c.length≤3) →
      let q:=bins_ F;let R:=slots_ F;let es:=endpoint (q:=q) F;let K:=total F
      (∀i<K,∃c,fits R (state R es i) (es i) c) →
      let v:=env F;let out:=NativeBinary.memory (Fields.bits (f (Fields.word (write F))))
      Atlas after_ n₀ v out (vacant R K es R) ∧ Atlas second n₁ v out (vacant R K es (R+R)) ∧
        returned R K (PermissionExposedAutomaticLayout.address F) es out:=by
  obtain ⟨D,o,f,A,e,print_,calc_⟩:=PermissionBareLayoutFile.cells code top
  refine ⟨D,o,f,A,e,print_,?_⟩;intro n F small three;dsimp only;intro space
  let v:=env F;let q:=bins_ F;let R:=slots_ F;let es:=endpoint (q:=q) F;let K:=total F
  let m:=PermissionBareLayoutFile.bank F;let out:=NativeBinary.memory (Fields.bits (f (Fields.word (write F))))
  let final_:=rows 0 m (code.rows v)
  obtain ⟨k_,q_,r_,a_,base⟩:=fields F
  have old:returned R K (PermissionExposedAutomaticLayout.address F) es m:=PermissionBareDegreePacking.evaluated F space three
  have run:returned (slots.eval v) (count.eval v) (start.eval v) es m:=by
    change returned (slots.eval (env F)) (count.eval (env F)) (start.eval (env F)) _ _;rw [k_,r_,a_];exact old
  have correct:=main v m es q_ run
  dsimp only at correct
  change Atlas after_ n₀ (env F) final_ (vacant (slots.eval (env F)) (count.eval (env F)) es (slots.eval (env F))) ∧
    Atlas second n₁ (env F) final_ (vacant (slots.eval (env F)) (count.eval (env F)) es (slots.eval (env F)+slots.eval (env F))) ∧
    agree (after_.eval v) final_ m at correct
  rw [r_,k_] at correct
  have same:agree (top.eval v) out final_:=calc_ n F small
  have early:second.eval v≤top.eval v:=by
    have h:=grid_after second n₁ v;have e:=span_ second n₁ v;change _≤(end_ second n₁).eval v;omega
  have first_:after_.eval v≤second.eval v:=by
    have h:=grid_after after_ n₀ v;have e:=span_ after_ n₀ v;change _≤(end_ after_ n₀).eval v;omega
  refine ⟨atlas_congr after_ n₀ v _ _ out (fun i hi=>same i (hi.trans_le early)) correct.1,
    atlas_congr second n₁ v _ _ out same correct.2.1,?_⟩
  apply frozen R K _ es old
  intro i hi
  have pre:i<after_.eval v:=hi.trans_eq base.symm
  exact (same i (pre.trans_le (first_.trans early))).trans (correct.2.2 i pre)

end Paper7.PermissionBareVacantProgram
#print axioms Paper7.PermissionBareVacantProgram.ordinary
