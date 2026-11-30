import Paper7.GlobalParityHostIncidence
import Paper7.GlobalParityClockNames
import Paper7.GlobalParityPhysicalJoin

/-! Every directed nonloop arc occupies its original row-major position.
A target at the designated root emits the original constant. All other
targets emit the complete ruled clock and actual selection guard. -/
namespace Paper7.GlobalParityHostArcs
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityGateBlocks GlobalParityHostIncidence GlobalParityMatchingRecords GlobalParityTruthRecords
open GlobalParityPhysicalJoin GlobalParityPublicArcNames PermanentEncoding HCSwitch
structure Data_ (A:Type) where
  D:A
  K:A
  s:A
  t:A
def Data_.map (f:A→B) (z:Data_ A):Data_ B:=⟨f z.D,f z.K,f z.s,f z.t⟩
def dataVal {k:ℕ} (a:Data_ (Term k)) (v:Fin k→ℕ):=a.map (Term.eval v)
def move {k m:ℕ} (r:Fin k→Fin m) (a:Data_ (Term k)):=a.map (Term.rename r)
theorem moved (r:Fin k→Fin m) (a:Data_ (Term k)) (v:Fin m→ℕ):dataVal (move r a) v=dataVal a (v∘r):=by
  simp [dataVal,move,Data_.map,Term.renamed]
def piece {k:ℕ} (a:Data_ (Term k)):Code k:=.test a.t (.constant 0) (line (.constant true))
    (GlobalParityArcSchedule.guard (a.D.times (a.D.minus (.constant 1))) a.s a.t a.K (compact a.D a.s a.t))
def raw (a:Data_ ℕ):List (Row ℕ):=if a.t=0 then [.constant true] else
  GlobalParityClockRecords.clock a.K (fun j=>a.D*(a.D-1)+a.s*a.K+j.val) (fun j=>a.D*(a.D-1)+a.t*a.K+j.val)++
    [.input (numeric a.D a.s a.t),.binary (fun selected ok=>!selected || ok) 0 1]
theorem written (a:Data_ (Term k)) (v:Fin k→ℕ):(piece a).denote val_ v=raw (dataVal a v):=by
  by_cases h:a.t.eval v=0
  · rw [piece,Blocks.denote,show (Term.constant 0).eval v=0 from rfl,if_pos (show a.t.eval v≤0 by omega),raw,if_pos (show (dataVal a v).t=0 from h)];rfl
  · rw [piece,Blocks.denote,show (Term.constant 0).eval v=0 from rfl,if_neg (show ¬a.t.eval v≤0 by omega),raw,if_neg (show (dataVal a v).t≠0 from h),GlobalParityArcSchedule.original,Term.times_value,compact_];rfl
def pairs (D K:Term k):Blocks (fun i=>Data_ (Term i)) k:=
  .each D (.each D.up (diff (idx _).up (idx _) (.one ⟨D.up.up,K.up.up,(idx _).up,idx _⟩)))
def shape (D K:ℕ):=(List.range D).flatMap (fun s=>(List.range D).flatMap (fun t=>if s=t then [] else [Data_.mk D K s t]))
theorem visited (D K:Term k) (v:Fin k→ℕ):(pairs D K).denote dataVal v=shape (D.eval v) (K.eval v):=by
  rw [pairs,Blocks.denote,shape];apply List.flatMap_congr;intro s _
  rw [Blocks.denote,Term.lifted];apply List.flatMap_congr;intro t _
  rw [diff_,Term.lifted,idx_val,idx_val];split
  · rfl
  · change [Data_.mk (D.up.up.eval _) (K.up.up.eval _) ((idx k).up.eval _) ((idx _).eval _)]=_
    simp only [Term.lifted,idx_val]
def program (D K:Term k):Code k:=GlobalParityConjunctionSchedule.build move piece (pairs D K)
theorem numeric_ (D K:Term k) (v:Fin k→ℕ):(program D K).denote val_ v=conjunction ((shape (D.eval v) (K.eval v)).map raw):=by
  rw [program,GlobalParityConjunctionSchedule.correct dataVal move piece raw moved written,visited]
def actual_ (k:ℕ) (e:Edge (loopless D)):Data_ ℕ:=⟨D,k,e.val.1.val,e.val.2.val⟩
theorem row_ (k:ℕ) (i:Fin D):
    (GraphEdgeLists.out (loopless D) i).map (actual_ k)= (List.range D).flatMap (fun j=>if i.val=j then [] else [Data_.mk D k i.val j]):=by
  rw [GraphEdgeLists.out,List.filterMap_eq_flatMap_toList,List.map_flatMap,←List.map_coe_finRange,List.flatMap_map]
  apply List.flatMap_congr;intro t _
  by_cases same:i=t
  · subst t;simp [loopless]
  · rw [dif_pos (show loopless D i t=true from decide_eq_true same),if_neg (fun h=>same (Fin.ext h))];rfl
theorem arcs_ (D k:ℕ):(GraphEdgeLists.all (loopless D)).map (actual_ k)=shape D k:=by
  rw [GraphEdgeLists.all,List.map_flatMap,shape,←List.map_coe_finRange,List.flatMap_map]
  apply List.flatMap_congr;intro i _;rw [List.map_coe_finRange];exact row_ k i
theorem arc_ (e:Edge (loopless (d+1))) (k:ℕ):
    (GlobalParityVerifierFile.arc_ (k:=k) (src (loopless _)) (dst (loopless _)) 0 e).map (mapped (fun x=>(input d k x).val))=raw (actual_ k e):=by
  by_cases hit:dst (loopless _) e=0
  · rw [GlobalParityVerifierFile.arc_,if_pos hit,raw,if_pos (show (actual_ k e).t=0 from congrArg Fin.val hit)];rfl
  · rw [GlobalParityVerifierFile.arc_,if_neg hit,raw,if_neg (show (actual_ k e).t≠0 from fun eq=>hit (Fin.ext eq)),List.map_append,GlobalParityClockNames.clock_]
    have a (i:Fin (d+1)) (j:Fin k):(input d k (.inr (i,j))).val=(d+1)*d+i.val*k+j.val:=bit_id i j
    simp only [Function.comp_def,a,List.map_cons,List.map_nil,mapped,edge_id];rfl
theorem source_ (D K:Term k) (v:Fin k→ℕ) (dimension:D.eval v=d+1):
    (program D K).denote val_ v=(conjunction ((GraphEdgeLists.all (loopless (d+1))).map
      (GlobalParityVerifierFile.arc_ (k:=K.eval v) (src (loopless _)) (dst (loopless _)) 0))).map (mapped (fun x=>(input d (K.eval v) x).val)):=by
  rw [numeric_,dimension,←arcs_,map_conj,List.map_map,List.map_map]
  apply congrArg conjunction;apply List.map_congr_left;intro a _;exact (arc_ a _).symm
#print axioms source_
end Paper7.GlobalParityHostArcs

