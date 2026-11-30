import Paper7.FinitePrecisionPublicPathsWidths
import Paper7.FinitePrecisionErrorBinaryCompiler

/-! From an original shared integer DAG and a selected output, obtain the
actual nonuniform finite bit circuit at widths given by longest paths.
Only records with a route to the output retain their operations. -/

namespace Paper7.NumericalPrecision.PublicPaths
open SharedCircuit BinaryTrace WordSimulation BinaryPanel
variable {I : Type} {n : ℕ}

theorem label_integer (target P : ℕ) (p : Program (Op I) n) (need : Fin n → Option ℕ)
    (cap : ∀i,width target (need i)≤P) (closed : Closed p need) (x : I→ℤ)
    (i : Fin n) (b : ℕ) (live : need i=some b) :
    (label target P p need cap).run (BinaryTrace.Gate.integer x) i=p.run (Op.integer x) i := by
  induction p generalizing b with
  | empty => exact i.elim0
  | push p g ih =>
    refine Fin.cases (fun (h : need 0=some b) => ?_) (fun j h => ?_) i live
    · have prev (j) (s : ℕ) (step : edge g j=some s) :
          (label target P p (need∘Fin.succ) (fun i => cap i.succ)).run (BinaryTrace.Gate.integer x) j=
            p.run (Op.integer x) j := by
        obtain ⟨q,eq,_⟩ := closed.2 b h j s step
        exact ih _ _ closed.1 j q eq
      simp only [label,Program.run,Fin.cases_zero,BinaryTrace.Gate.integer,h,retain]
      cases g with
      | input i | constant z => rfl
      | ring op i j => simp only [Op.integer,prev i 0 (by simp [edge]),prev j 0 (by simp [edge])]
      | shift i s => simp only [Op.integer,prev i s (by simp [edge])]
    · exact ih _ _ closed.1 j b h

theorem labeled_integer (p : Program (Op I) n) (out : Fin n) (target : ℕ) (x : I→ℤ) :
    (labeled p out target).run (BinaryTrace.Gate.integer x) out=p.run (Op.integer x) out :=
  label_integer target _ p _ _ (sweep_closed p (seed out)) x out 0 (longest_self p out)

theorem word_output (p : Program (Op I) n) (out : Fin n) (target : ℕ) (x : I→ℤ) :
    let P := peak target (longest p out)
    repr ((labeled p out target).run (BinaryTrace.Gate.word (fun i => BitVec.ofInt P (x i))) out)≡
      p.run (Op.integer x) out [ZMOD (2:ℤ)^target] := by
  have exact := BinaryTrace.run_correct (labeled p out target) (labeled_adequate p out target) x out
  rw [labeled_integer,labeled_width,longest_self] at exact
  exact exact

theorem compiled_output (p : Program (Op I) n) (out : Fin n) (target : ℕ) (x : I→ℤ) :
    let P := peak target (longest p out)
    let c := compile (labeled p out target)
    let input := fun q : BinaryTrace.Input I P => bits (BitVec.ofInt P (x q.1)) q.2
    repr (bitWord (fun j => c.run input (out,j)))≡p.run (Op.integer x) out [ZMOD (2:ℤ)^target] ∧
      c.gates≤n*(32*(P+1)^2) := by
  let P := peak target (longest p out)
  let xh (i : I) := BitVec.ofInt P (x i)
  have val := compile_value (labeled p out target) xh
  dsimp only
  refine ⟨?_,compile_cost _⟩
  change repr (bitWord fun j => (compile (labeled p out target)).run (fun q => bits (xh q.1) q.2) (out,j))≡_ [ZMOD _]
  rw [val]
  change repr (bitWord (bits ((labeled p out target).run (BinaryTrace.Gate.word xh) out)))≡_ [ZMOD _]
  rw [bitWord_bits]
  exact word_output p out target x

end Paper7.NumericalPrecision.PublicPaths

#print axioms Paper7.NumericalPrecision.PublicPaths.label_integer
#print axioms Paper7.NumericalPrecision.PublicPaths.compiled_output
