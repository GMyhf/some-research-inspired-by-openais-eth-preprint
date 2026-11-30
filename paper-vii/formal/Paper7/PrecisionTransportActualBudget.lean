import Paper7.PrecisionTransportPublicFrame
import Paper7.PrecisionTransportMaximumFile
import Paper7.PrecisionTransportPoleFromWords
import Paper7.NativeValuePublicSweep

/-! On a reached original graph the ordinary machine runs the real
dyadic point schedule, reads each printed local multiplicity, computes
each signed quotient-jet pair, scans its actual bits, and returns the
maximum pole A_v. No coefficient file or guard budget is supplied. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.Original
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeMesh
  NativeDfsSchedule.Point.Menu NativeHermiteMachine.Mesh NativeBinary FinitePrecision
  NativeValueOracle NativeValueOracle.PublicLagrange NativePhysicalSlots CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes
abbrev Orders (p:PublicLagrange.At):=count (h p.1.s.E p.1.z.u) p.2
abbrev Query:=Σp:PublicLagrange.At,Fin (Orders p)
def query (q:Query):Files.Word:=Files.pair (PublicLagrange.raw q.1) (tally q.2.val)
abbrev coord_ (q:Query):Index q.1.1.s.a q.1.1.z.u q.1.1.s.E:=⟨q.1.2,q.2⟩
abbrev realWidth (q:Query):=bitWidth (coord_ q)
abbrev numerator_ (q:Query):=left (M:=q.1.1.s.E) q.1.2 q.2.val
abbrev denominator_ (q:Query):=right (M:=q.1.1.s.E) q.1.2 q.2.val
def pole_ (q:Query):=pole (coefficient q.1.1.s.E q.1.2 q.2)
def pointBudget (p:PublicLagrange.At):ℕ:=Finset.univ.sup (fun j:Fin (Orders p)=>pole_ ⟨p,j⟩)
theorem orders:Prints PublicLagrange.raw (fun p=>tally (Orders p)):=
  (copy PublicLagrange.raw).second.then_ ((NodePoint.field 6).reindex (fun p:PublicLagrange.At=>(p.1.q p.2).node))
theorem scheduled_query:Prints query (fun q=>Fields.bits (source_ (coord_ q))):=by
  let p:=copy query;let par:=fun q:Query=>q.1.1.z
  let i:=fun q:Query=>q.1.2.val.val;let j:=fun q:Query=>q.2.val
  have graph:=NativeDfsActive.request query par i j p.first.second.first p.first.second.second p.second
  obtain ⟨D,o,f,A,e,clk,pre⟩:=scheduled
  apply graph.raw clk;intro q;let P:=par q;let s:=P.site
  have live:0<(s.scale/s.delta).log2:=(by decide:0<6).trans_le s.large
  have at_:=pre (P.params (i q) (j q)) P.geometry s.pos (consistent P) s.active live q.1.2 rfl
  exact congrArg Fields.bits at_
theorem row:Prints query (fun q=>encode (realWidth q) (numerator_ q:FinitePrecision.Word (realWidth q))++
    encode (realWidth q) (denominator_ q:FinitePrecision.Word (realWidth q))):=by
  obtain ⟨E,v,g,B,d,run_,actual⟩:=PublicFile.ordinary
  exact scheduled_query.raw run_ (fun q=>actual q.1.2 q.2)
theorem word_pole:Prints query (fun q=>tally (pole_ q)):=by
  have fit (q:Query):(numerator_ q).natAbs<2^realWidth q ∧ (denominator_ q).natAbs<2^realWidth q:=by
    have t:=heights (M:=q.1.1.s.E) q.1.2 q.2
    exact ⟨(Nat.le_mul_of_pos_left _ (by decide:0<2)).trans_lt t.1,(Nat.le_mul_of_pos_left _ (by decide:0<2)).trans_lt t.2⟩
  have read_:=FirstBit.pair_pole query realWidth numerator_ denominator_ (fun q=>nonzero q.1.2 q.2.val) fit row
  apply read_.congr;intro q;apply congrArg tally
  exact (computed _ _ _ (nonzero _ _) (fit q).1 (fit q).2).trans (congrArg pole (ratio q.1.2 q.2).symm)
theorem point_max:Prints PublicLagrange.raw (fun p=>tally (pointBudget p)):=
  Maximum.vector PublicLagrange.raw Orders (fun p j=>pole_ ⟨p,j⟩) orders word_pole
theorem hit (b:Level) (t:b.z.points):PublicSweep.pick ⟨b,number t⟩=t:=by
  have yes:PublicSweep.kept ⟨b,number t⟩=true:=(member ..).mp (belongs t)
  rw [PublicSweep.pick,dif_pos yes]
  exact Subtype.ext (number_slot t)
theorem cover (b:Level):
    Finset.univ.sup (fun q:Fin (PublicSweep.N b)=>pointBudget (PublicSweep.target ⟨b,q⟩))=budget b.s.a b.z.u b.s.E:=by
  apply Nat.le_antisymm
  · apply Finset.sup_le;intro q _
    apply Finset.sup_le;intro j _;exact pole_budget (coord_ ⟨PublicSweep.target ⟨b,q⟩,j⟩)
  · apply Finset.sup_le;intro i _
    have one:pole (coefficient b.s.E i.1 i.2)≤pointBudget ⟨b,i.1⟩:=Finset.le_sup (s:=Finset.univ) (f:=fun j=>pole_ ⟨⟨b,i.1⟩,j⟩) (Finset.mem_univ i.2)
    have target_:PublicSweep.target ⟨b,number i.1⟩=⟨b,i.1⟩:=congrArg (fun t=>(⟨b,t⟩:PublicLagrange.At)) (hit b i.1)
    rw [←target_] at one
    exact one.trans (Finset.le_sup (s:=Finset.univ) (f:=fun q=>pointBudget (PublicSweep.target ⟨b,q⟩)) (Finset.mem_univ (number i.1)))
theorem guard:Prints PublicSweep.raw (fun b=>tally (budget b.s.a b.z.u b.s.E)):=by
  have all_:=Maximum.vector PublicSweep.raw PublicSweep.N (fun b q=>pointBudget (PublicSweep.target ⟨b,q⟩))
    PublicSweep.high (PublicSweep.source.then_ (point_max.reindex PublicSweep.target))
  exact all_.congr (fun b=>congrArg tally (cover b))
end Paper7.NativeRow.PublicFile.Original
#print axioms Paper7.NativeRow.PublicFile.Original.row
#print axioms Paper7.NativeRow.PublicFile.Original.guard
