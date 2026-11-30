import Paper7.NormalBarrierCircuitWindow
import Paper7.NormalBarrierWholeCut

/-! The quadratic graph bit is realized by a linear-size ordinary
parity gate circuit, its uniquely extended fixed CNF, and the true
high-working-ring reflected native child. -/

noncomputable section
namespace Paper7.NormalBarrier.ParityWindow
open DNNF Crossing CircuitOrdinary TruthComposition NativeNetwork SourceSeats ExposureSeats
open scoped BigOperators Classical
variable {I:Type} [Fintype I] [LinearOrder I] (G:Graph I)

def andPair (p:I×I) : Circuit I := combine (·&&·) (ofExpr (.input p.1)) (ofExpr (.input p.2))
def program : List (I×I)→Circuit I
  | [] => constant false
  | p::ps => combine Bool.xor (andPair p) (program ps)
def computer := program (graphEdges G).toList

omit [Fintype I] [LinearOrder I] in
theorem program_value (ps:List (I×I)) (x:I→Bool) : (program ps).eval x=(xorEdges ps).run x () := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [program,andPair,combine_eval,ofExpr_eval,BooleanExpressions.Expr.eval,
      xorEdges,WordSimulation.Block.run_combine,WordSimulation.Block.run,ih]

omit [Fintype I] [LinearOrder I] in
theorem program_length (ps:List (I×I)) : (program ps).length=4*ps.length+1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [program,andPair,combine_length,ofExpr_length,BooleanExpressions.Expr.charge,ih,List.length_cons]; omega

theorem computer_size : (computer G).length=4*(graphEdges G).card+1 := by simp [computer,program_length]

theorem computer_correct (x:I→Bool) : bit ((computer G).eval x)=quadratic G x :=
  (congrArg bit (program_value (graphEdges G).toList x)).trans ((parity_circuit G).2 x)

variable {k r b n:ℕ} {R S:Type} [CommRing R] [CommRing S]
  (l:V (computer G)→SourceSeats.Word (k+2) r) (c:E (computer G)→SourceSeats.Word (k+2) r)
  (slots:E (computer G)×Bool ↪ Segment k r b) (good:∀e,Core (cell (seat (slots e) 0)))
  (classes:∀e,cell (seat (slots e) 0)=originalClass (own (computer G)) l c e)
  (pol:Units slots→Bool) (g₀:Fin r) (core:∀v,l v 0=g₀)

abbrev actual (z:I→Bool) : R := contraction (circuitChild (n:=n) (computer G) l c slots good classes pol z g₀)

include core in
theorem quotient_bit (ψ:R→+*S) (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:S)^((k+2)+1)=0) (x:I→Bool) :
    ψ (actual (n:=n) G l c slots good classes pol g₀ x)=if quadratic G x=0 then 0 else 1 := by
  rw [actual,circuit_window (computer G) l c slots good classes pol g₀ core ψ φ hp,←computer_correct G x]
  cases (computer G).eval x <;> simp [bit]

end Paper7.NormalBarrier.ParityWindow

#print axioms Paper7.NormalBarrier.ParityWindow.computer_size
#print axioms Paper7.NormalBarrier.ParityWindow.quotient_bit
