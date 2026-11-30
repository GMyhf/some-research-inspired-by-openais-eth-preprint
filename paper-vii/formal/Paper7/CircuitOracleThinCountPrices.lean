import Paper7.CircuitOracleThinCountScale

/-! Bound the actual packet generator, marked-tape map, and oracle
submission costs by polynomials in the common numeric envelope. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinCount.Scaling
open ReductionLanguages Preparation
set_option maxHeartbeats 400000

theorem prepare_fee (w : ℕ→ℕ) (m : Payload.Program) : B w m (fee m) := by
  have n:=raw w m
  have j:=index w m
  have a:=actual_clock w m
  have t:=clock w m
  have d:=Bound.comp width_poly j
  have l : B w m (fun _ _=>(CountBank.label m).length):=Bound.constant _
  have lead := ((l.add (Bound.constant 2)).add ((((Bound.constant 10).mul n).add (Bound.constant 3)).add (((Bound.constant 7).mul j).add (Bound.constant 2))))
  have sw := (j.add (Bound.constant 1))
  have digit := (((Bound.constant 1).add ((((Bound.constant 7).mul j).add (Bound.constant 2)).add (((Bound.constant 7).mul sw).add (Bound.constant 2)))).add ((((((Bound.constant 8).mul j).add (Bound.constant 8)).mul sw).add (Bound.constant 1)).add (((Bound.constant 10).mul j).add (Bound.constant 10))))
  have bin := ((Bound.constant 1).add ((((Bound.constant 7).mul j).add (Bound.constant 2)).add ((((((Bound.constant 8).mul j).add (Bound.constant 9)).mul j).add (Bound.constant 1)).add ((Bound.constant 1).add ((((Bound.constant 1).add digit).mul sw).add (Bound.constant 1))))))
  have measure := ((Bound.constant 1).add ((((Bound.constant 7).mul j).add (Bound.constant 2)).add (((((Bound.constant 8).mul j).add (Bound.constant 9)).mul j).add (Bound.constant 1))))
  have head := (measure.add (((((Bound.constant 10).mul d).add (Bound.constant 3)).add ((l.add (Bound.constant 3)).add (((Bound.constant 3).mul d).add (Bound.constant 1)))).add bin))
  have seed := ((((Bound.constant 2).mul j).add (Bound.constant 1)).add ((((Bound.constant 7).mul n).add (Bound.constant 2)).add ((((Bound.constant 7).mul n).add (Bound.constant 2)).add ((((Bound.constant 7).mul d).add (Bound.constant 2)).add ((((Bound.constant 3).mul d).add (Bound.constant 1)).add ((Bound.constant 3).add ((l.add (Bound.constant 2)).add (Bound.constant 1))))))))
  have payload := (((n.add d).add d).add (l.add (Bound.constant 1)))
  have tail := ((a.add (((Bound.constant 3).mul t).add (Bound.constant 1))).add (((((Bound.constant 2).mul ((n.add (Bound.constant 2)).add payload)).add (Bound.constant 1)).mul (Bound.constant 10)).add (Bound.constant 1)))
  exact (((((lead.add head).add (Bound.constant 1)).add (((Bound.constant 2).mul n).add (Bound.constant 1))).add (Bound.constant 1)).add (seed.add tail))

theorem generator (w : ℕ→ℕ) (m : Payload.Program) : B w m (fun n _=>work m n) := by
  have n:=raw w m
  have a:=actual_clock w m
  have cap : B w m (fun n _=>limit m n):=(prepare_fee w m).sup
  have t:=clock w m
  have init := (((((Bound.constant 7).mul n).add (Bound.constant 2)).add ((Bound.constant 3).add (Bound.constant 1))).add (a.add ((((Bound.constant 3).mul t).add (Bound.constant 1)).add (((Bound.constant 2).mul (n.add (Bound.constant 2))).add (Bound.constant 1)))))
  exact (((((((((Bound.constant 2).mul n).add (Bound.constant 1)).add (Bound.constant 1)).add init).add (Bound.constant 1)).add (t.mul ((((Bound.constant 2).mul cap).add (Bound.constant 5)).add (Bound.constant 2)))).add (Bound.constant 1)).add (((Bound.constant 2).mul cap).add (Bound.constant 3)))

theorem width_time {w : ℕ→ℕ} (H : WidthMachine.Computes w) : PolyBound (ThinInput.time H 0) := by
  have square : PolyBound (fun n=>ThinInput.square n 0):=(((PolyBound.identity.add (PolyBound.constant 0)).add (PolyBound.constant 2)).pow 2)
  have cost : PolyBound (WidthMachine.time H):=(BinaryLength.polynomial.add (PolyBound.constant 1)).add H.polynomial
  exact ((ThinInput.poly 0).add (PolyBound.constant 1)).add (cost.comp square)

theorem mapper {w : ℕ→ℕ} (h : Stage.Thin.Hypotheses w) (H : WidthMachine.Computes w) (m : Payload.Program) :
    B w m (localTime H m) := by
  have p:=packet w m
  have v:=value h m
  have z:=source w m
  have g:=capacity h m
  have d:=Bound.comp width_poly v
  have t:=Bound.comp (width_time H) z
  have parser:=Bound.comp (GatePrinter.parser_poly PolyBound.identity) v
  have joiner := ((((Bound.constant 5).mul d).add ((Bound.constant 2).mul p)).add (Bound.constant 6))
  have pre := (((((((Bound.constant 3).mul p).add (Bound.constant 5)).add (Bound.constant 1)).add (((((Bound.constant 3).mul z).add (Bound.constant 8)).add (Bound.constant 1)).add t)).add (Bound.constant 1)).add joiner)
  have grow := (((Bound.constant 1).add ((Bound.constant 4).mul (((Bound.constant 7).mul v).add (Bound.constant 2)))).add ((Bound.constant 1).add ((((((Bound.constant 10).mul g).add (Bound.constant 5)).mul ((Bound.constant 4).mul v)).add (Bound.constant 2)).add ((Bound.constant 3).mul g))))
  have addrs := ((((parser.add (Bound.constant 1)).add p).add (Bound.constant 1)).add grow)
  exact ((pre.add (Bound.constant 1)).add ((addrs.add (p.add g)).add (Bound.constant 4)))

theorem total_bound {w : ℕ→ℕ} (h : Stage.Thin.Hypotheses w) (H : WidthMachine.Computes w) (m : Payload.Program) :
    ∃P,PolyBound P ∧ ∀n,total H m n≤P (scale w m n) := by
  have c:=clock w m
  have p:=packet w m
  have a:=address h m
  have v:=mapper h H m
  have f := generator w m
  have inp : B w m (fun n _=>inputSize m n):=Bound.sum (((Bound.constant 2).mul p).add (Bound.constant 1)) c
  have out : B w m (fun n _=>streamSize w m n):=Bound.sum (((Bound.constant 2).mul a).add (Bound.constant 1)) c
  have q : B w m (fun n _=>queryFee w m n):=Bound.sum (((Bound.constant 3).mul a).add (Bound.constant 3)) c
  have maps : B w m (fun n _=>mappedFee H m n) := by
    apply Bound.sum _ c
    exact (((((Bound.constant 7).mul p).add ((Bound.constant 6).mul v)).add ((Bound.constant 2).mul a)).add (Bound.constant 14))
  have total_ : B w m (fun n _=>total H m n) := by
    exact ((((((f.add inp).add (Bound.constant 4)).add (Bound.constant 1)).add ((maps.add out).add (Bound.constant 2))).add (Bound.constant 1)).add ((Bound.constant 1).add q))
  obtain ⟨P,good,le⟩:=total_
  exact ⟨P,good,fun n=>le n 0 (Nat.zero_le _)⟩

end Paper7.CircuitLanguages.Relativized.Counter.ThinCount.Scaling
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinCount.Scaling.total_bound

