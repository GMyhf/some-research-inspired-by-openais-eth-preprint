import NativeMeasuredSchedule
import NativeEvaluatorClock
import NativeDispatcher

/-! A forward issuer may print only the exact Graph.source bytes. The
header is physically produced from the retained bare input in the same
standard run, never furnished by the caller or included in the query sender's
correctness assumption. The exponential Direct callback tax is retained. -/
noncomputable section
set_option maxHeartbeats 2400000
namespace Paper7.DiagonalCompose.ScheduleClock
open DefinitionalCNF WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Files NativeDfsActive.Direct NativeValueOracle.CNFPad WordClass.Physical
open CP131.DiagonalRaw

theorem emit_prefix {A : Type} (src : A→List Bool) (d : A→Fin 8→Nat)
    (counter : ∀j,Num src (fun a=>d a j)) (n : Nat) (fit : n≤8) :
    Prints src (fun a=>(RawFamily.header (d a) n fit).flatMap
      (NativeGraphFrame.bytes (by decide : 8≤252))) := by
  induction n with
  | zero => exact constant src []
  | succ n ih =>
    let j : Fin 8 := ⟨n,fit⟩
    let code := NativeGraphFrame.bytes (by decide : 8≤252) (RawFamily.Token.parameter j)
    have field : Prints src (fun a=>(List.replicate (d a j) (RawFamily.Token.parameter j)).flatMap
        (NativeGraphFrame.bytes (by decide : 8≤252))) := by
      apply ((counter j).then_ (substitute _ (fun _=>code))).congr
      intro a
      change (tally (d a j)).flatMap (fun _=>code)=_
      simpa only [tally,List.length_replicate,code] using
        NativePhysicalSlots.File.replicated (tally (d a j)) (RawFamily.Token.parameter j)
          (NativeGraphFrame.bytes (by decide : 8≤252))
    exact ((ih (by omega)).append field).congr (fun a=>by
      simp only [RawFamily.header,List.flatMap_append,j])

theorem header_from_source (p H dt : Nat) (full : Bool) :
    Prints (fun j : MeasuredSchedule.SourceJob=>raw j.1)
      (fun j=>(diagonalHeader j.1.F p H dt full).bytes) := by
  let X := MeasuredSchedule.SourceJob
  let d := fun j : X=>(actual j.1.F p H dt full).dims
  have result := emit_prefix (fun j : X=>raw j.1) d
    (MeasuredSchedule.originalField p H dt full) 8 le_rfl
  apply result.congr
  intro j
  let bytesAt (m : Nat) :=
    let G := CNFCloning.encode j.1.F
    let s := m+1
    let w := PermissionDiagonalSource.sourceWidth G s p H dt
    let b3 := if full then PermissionDiagonalProbe.exterior G s w +
      PermissionDiagonalOriginal.b₃ G s w else PermissionDiagonalOriginal.b₃ G s w
    CP131.DiagonalPublicProgram.headerBytes (PermissionLucasFile.dimensions (w-1) (m+2)
      (PermissionDiagonalOriginal.k₀ G s) b3 (PermissionDiagonalOriginal.b₅ G s)
      0 (PermissionUniversalAugmentedSize.old G) m)
  change bytesAt j.1.n = bytesAt (Fintype.card (Fin j.1.n))
  rw [Fintype.card_fin]

theorem joint_from_raw (p H dt : Nat) (full : Bool)
    {h : MeasuredSchedule.SourceJob→Problem}
    (send : Prints (fun j=>raw j.1) (fun j=>(h j).source)) :
    Prints (fun j=>raw j.1) (fun j=>pair (h j).source
      (diagonalHeader j.1.F p H dt full).bytes) :=
  send.both (header_from_source p H dt full)

theorem counted_from_query_printer (p H dt rank : Nat) (full : Bool)
    (h : MeasuredSchedule.SourceJob→Problem)
    (send : Prints (fun j=>raw j.1) (fun j=>(h j).source))
    (rows : Prints (fun z : Dispatch.StarAt h=>Dispatch.request (h z.1) z.2)
      (fun z=>NativeBinary.encode (h z.1).g.p ((h z.1).entry z.2.2
        (NativeDfsLeaf.OwnerFile.Query.mk (h z.1).geom z.2.1 z.2.2).ports 0)))
    (match_ : ∀j,NativeBackend.Matches (h j) j.1.F rank p H dt full) :
    ∃Z : Decider, ∃q : Fin Z.k, ∃c a C e U u V v : Nat, ∀i,
      let Wd := diagonalHeader i.1.F p H dt full
      let P := U*((raw i.1).length+1)^u
      let Q := V*((pair (h i).source Wd.bytes).length+Wd.p+1)^v
      let T := c*(Dispatch.peakRequest (h i)+1)^a
      let W := C*((h i).source.length+1)^e+256*T
      ∃t ≤ P+1+Q+NativeBackend.fee C e (h i) T,
      FileCall.Returns Z q (Fields.word (raw i.1)) (Fields.word (diagonalCountBits i.1.F))
        t (max P (Q+W)) := by
  obtain ⟨M,m,c,a,legal⟩:=Dispatch.valid_from_print h
    (fun i=>(match_ i).2.1) rows (fun _=>rfl)
  obtain ⟨D,d,C,e,direct⟩:=direct_with_space M m
  let w := fun i : MeasuredSchedule.SourceJob=>diagonalHeader i.1.F p H dt full
  let value := fun i : MeasuredSchedule.SourceJob=>diagonalWord i.1.F rank p H dt full
  obtain ⟨Z,q,U,u,V,v,run_⟩:=from_joint_frontend (fun i=>raw i.1) (fun i=>(h i).source)
    (fun i=>diagonalCountBits i.1.F) w value (joint_from_raw p H dt full send) D d
  refine ⟨Z,q,c,a,C,e,U,u,V,v,?_⟩
  intro i
  let T := c*(Dispatch.peakRequest (h i)+1)^a
  let W := C*((h i).source.length+1)^e+256*T
  have localLaw : (h i).valid M m T T := legal i _ (Dispatch.ask_bound (h i))
  obtain ⟨t,ht,bk⟩:=direct (h i) i.1.F rank p H dt T T full localLaw (match_ i)
  rw [package_reply_matches] at bk
  obtain ⟨s,hs,done_⟩:=run_ i t W bk (reader_value i.1.F rank p H dt full)
  have len : (NativeBinary.encode (w i).p (value i)).length=(w i).p :=
    NativeBinary.encode_length _
  simp only [len] at hs done_
  exact ⟨s,hs.trans (Nat.add_le_add_left ht _),done_⟩

#print axioms emit_prefix
#print axioms header_from_source
#print axioms joint_from_raw
#print axioms counted_from_query_printer
end Paper7.DiagonalCompose.ScheduleClock
