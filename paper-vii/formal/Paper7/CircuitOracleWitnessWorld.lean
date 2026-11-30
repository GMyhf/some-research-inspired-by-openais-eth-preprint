import Paper7.CircuitOracleWitnessPhysical
import Paper7.CircuitOracleUnaryUP

namespace Paper7.CircuitLanguages.Relativized.WitnessWorld
open Gates Probes ReductionLanguages

def Decides (a : Exponent) (A : Word→Bool):Prop:=
  ∃K d : ℕ,∀{w : ℕ} (c : Circuit w),let x:=Fields.word (File.write c);let M:=CompactOutput.decider a
    ∃t≤K*(x.1+1)^d*2^(a.ticks w),let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ (M.readout S=true↔∃y,c.value A y=true)

def Counts (a : Exponent) (A : Word→Bool):Prop:=
  ∃K d f : ℕ,∀{w : ℕ} (c : Circuit w),let x:=Fields.word (File.write c);let M:=CompactCount.machine a
    ∃t≤K*(x.1+1)^d*2^(f*a.ticks w),let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ S.head (CompactCount.padded a)=0 ∧
        S.tape (CompactCount.padded a)=RawWriter.sourceCell
          (Fields.word (CircuitEncoding.Code.field (w+1) (Nat.card (Coordinates.Accept c A))))

def Searches (a : Exponent) (A : Word→Bool):Prop:=
  ∃K d f : ℕ,∀{w : ℕ} (c : Circuit w),let x:=Fields.word (File.write c);let M:=WitnessMachine.machine a
    (∃y,c.value A y=true)→∃t≤K*(x.1+1)^d*2^(f*a.ticks w),let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ S.head (WitnessMachine.result a)=0 ∧ ∃y : Fin w→Bool,c.value A y=true ∧
        S.tape (WitnessMachine.result a)=RawWriter.sourceCell (Fields.word (List.ofFn y))

theorem solvers (a : Exponent) (r : Raw→Bool):let A:=(CircuitScheme.scheme a.ticks).oracle r
    Decides a A ∧ Counts a A ∧ Searches a A:=by
  obtain ⟨K,d,solve⟩:=CompactOutput.decision a
  obtain ⟨B,j,g,count⟩:=WitnessPrice.original_count a
  obtain ⟨C,h,f,search⟩:=WitnessMachine.witness a
  exact ⟨⟨K,d,fun c=>solve r c⟩,⟨B,j,g,fun c=>count r c⟩,⟨C,h,f,fun c=>search r c⟩⟩

theorem simultaneous (a : Exponent):∃A : Word→Bool,Decides a A ∧ Counts a A ∧ Searches a A ∧
    ∀k : ℕ,∃L : Language,Complexity.UP A L ∧
      ∀{q h : ℕ} (M : Machine q h) (T : ℕ→ℕ) (C : ℝ),
        (∀ᶠn in Filter.atTop,(T n:ℝ)≤C*(2:ℝ)^(((n:ℝ)^(((k+1:ℕ):ℝ)*a.alpha))/32))→
          ¬DecidesWithin M A L T:=by
  obtain ⟨solve,count,search⟩:=solvers a (UnaryStage.completed a)
  exact ⟨UnaryStage.oracle a,solve,count,search,fun k=>⟨UnaryStage.language a (k+1),UnaryUP.separation a k⟩⟩

theorem square_root:∃A : Word→Bool,Decides UnaryStage.half A ∧ Counts UnaryStage.half A ∧ Searches UnaryStage.half A ∧
    ∃L : Language,Complexity.UP A L ∧ ∀{q h : ℕ} (M : Machine q h) (T : ℕ→ℕ) (C : ℝ),
      (∀ᶠn in Filter.atTop,(T n:ℝ)≤C*(2:ℝ)^((n:ℝ)^(4/3:ℝ)))→¬DecidesWithin M A L T:=by
  obtain ⟨solve,count,search⟩:=solvers UnaryStage.half (UnaryStage.completed UnaryStage.half)
  exact ⟨UnaryStage.oracle UnaryStage.half,solve,count,search,UnaryStage.language UnaryStage.half 3,
    UnaryUP.unambiguous _ _,fun M T C=>UnaryStage.original M T C⟩

end Paper7.CircuitLanguages.Relativized.WitnessWorld
#print axioms Paper7.CircuitLanguages.Relativized.WitnessWorld.simultaneous
#print axioms Paper7.CircuitLanguages.Relativized.WitnessWorld.square_root

