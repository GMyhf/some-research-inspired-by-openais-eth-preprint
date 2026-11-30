import CP131.RawBudgetFrame

namespace Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.Emit Boundary.BlockEntry NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.GateQueries
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open CircuitLanguages.Preparation.CountCompiler CircuitLanguages.Relativized CircuitLanguages.Relativized.Counter
open CapacityPatternsFinite QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

/-- The existing width reader needs only the real circuit prefix. It preserves
all subsequent digits, even in oversized or malformed budget frames. -/
theorem listSuffix (p : Graph w g) (out : Fin g) (tail : List Bool) :
    let x := Fields.word (source p out ++ tail)
    Decoder.At Listings.machine Listings.out x (Fields.word (Fields.unary w ++ (source p out ++ tail)))
      (100*(x.1+w+2)^2) := by
  let xs := source p out ++ tail
  let x := Fields.word xs
  let B := Code.width w g
  let c := circuit p out
  let rest := Code.field B g ++ (Code.block B c.table ++ (Code.field B (Code.address c.output) ++ tail))
  have spell : xs=Fields.unary B ++ (Code.field B w ++ rest) := by
    simp only [xs,source,QuadraticVerifier.RankReduction.Physical.GateQueries.circuit,c,rest,B,Code.write,Fields.unary,List.append_assoc]
  have room := Code.room w g
  change w+g+2<2^B at room
  obtain ⟨d,path,word⟩ := prefix_read B w xs rest (fun _=>false) (by omega) spell
  obtain ⟨t,ht,stop,zero,cells⟩ := warmed path
  rw [word] at ht cells
  have len : (Fields.unary w++xs).length=w+1+x.1 := by simp [Fields.unary,x,Fields.word]; omega
  have bw : B ≤ x.1 := by change B≤xs.length; rw [spell]; simp [Fields.unary]
  have pay : B*(10*w+5+2)≤(x.1+w+2)*(10*(x.1+w+2)+7) := Nat.mul_le_mul (by omega) (by omega)
  rw [len] at ht
  change t≤Listings.price B w x.1+(w+1+x.1)+4 at ht
  unfold Listings.price WidthReader.price at ht
  exact ⟨t,by nlinarith,stop,zero,cells⟩

/-- This measurement and comparison run begins on ordinary tapes. Any suffix
past the complete budget is rejected by printing the empty standard word. -/
theorem listedNormalizer : ∃D:Decider, ∃o:Fin D.k, ∃f:Input→Input, ∃A e:Nat,
    PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
    ∀ {w g} (p:Graph w g) (out:Fin g) (r k s h:Nat) (extra:List Bool),
      k<2^r → h<2^s → f (Fields.word (listedFile p out r k s h extra)) =
      (if extra=[] then originalInput p out k h else Fields.word []) := by
  let n : Term 1 := .var 0
  let base := powerBase n
  let cap := top base n
  obtain ⟨D,o,f,A,e,steps,bytes⟩ := plain_plan (family base n) (parsePlan n) (succT n) cap
  refine ⟨D,o,f,A,e,steps,?_⟩
  intro w g p out r k s h extra kfits hfits
  let ys := listedFile p out r k s h extra
  let v := fun _:Fin 1=>ys.length
  let m := memory ys
  let mid := rows 0 m ((family base n).rows v)
  have nv : n.eval v=ys.length := rfl
  obtain ⟨grid,keep⟩ := power_grid base n v m
  have head := frameFromTape p out r k s h extra mid (fun i hi=>keep i (by
    change i<ys.length at hi;rw [show base=powerBase n from rfl,power_base,nv];omega))
  have above : base.eval v≤cap.eval v := by change base.eval v≤base.eval v+_;omega
  have board : Board mid ys.length (cap.eval v) ((succT n).eval v) :=
    ⟨by simpa only [base,power_base,nv] using grid,le_rfl,by simpa only [base,power_base,nv] using above⟩
  have output := planRead board head (Code.room w g) kfits hfits n v nv
  have file := bytes (Fields.word ys) (show 0<n.eval v+1 from Nat.zero_lt_succ _)
  rw [Fields.bits_word] at file
  change Fields.bits (f (Fields.word ys))=text_ ((succT n).eval v) mid (cap.eval v) (parsePlan n) v at file
  have length_ : ys.length = w+1+(source p out).length+(r+1)+r+(s+1)+s+extra.length := by
    simp [ys,listedFile,sourceFile,ResidueSegments.unary_length,Nat.add_assoc]
  have correct : Fields.bits (f (Fields.word ys))=Fields.bits (if extra=[] then originalInput p out k h else Fields.word []) := by
    rw [file, output, expected]
    by_cases none : extra=[]
    · subst extra
      simp only [List.length_nil,Nat.add_zero] at length_
      rw [if_pos (by exact length_.symm),if_pos rfl,originalInput,Fields.bits_word];rfl
    · have positive : 0<extra.length := List.length_pos_iff.mpr none
      rw [if_neg (by omega),if_neg none,Fields.bits_word]
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word correct).trans (Fields.word_bits _))

/-- The physical front-end returns the very same marked word used by
`Raw.original_file`; on a trailing malformed frame it instead returns empty. -/
theorem normalizer : ∃D:Decider, ∃o:Fin D.k, ∃K d:Nat,
    ∀ {w g} (p:Graph w g) (out:Fin g) (r k s h:Nat) (extra:List Bool),
      k<2^r → h<2^s →
      Decoder.At D o (Fields.word (sourceFile p out r k s h ++ extra))
        (if extra=[] then originalInput p out k h else Fields.word [])
        (K*(measuredCost p out r k s h+extra.length+1)^d) := by
  obtain ⟨P,a,f,A,e,steps,bytes⟩ := listedNormalizer
  let S : Nat→Nat := fun u=>u+2
  have sizePoly : PolyBound S := PolyBound.identity.add (PolyBound.constant 2)
  obtain ⟨K,d,all⟩ := (((PolyBound.constant 100).mul (sizePoly.pow 2)).add (PolyBound.constant 1)).add
    ((PolyBound.constant A).mul (sizePoly.pow e))
  refine ⟨call Listings.machine Listings.out P,slot Listings.out a,K,d,?_⟩
  intro w g p out r k s h extra kfits hfits
  let x := Fields.word (sourceFile p out r k s h ++ extra)
  let y := Fields.word (listedFile p out r k s h extra)
  let n := measuredCost p out r k s h+extra.length
  have len : x.1+w+2=n+2 := by simp [x,n,measuredCost,Fields.word,Nat.add_assoc];omega
  have ylim : y.1+1=n+2 := by simp [y,n,measuredCost,listedFile,Fields.word,ResidueSegments.unary_length,Nat.add_assoc];omega
  have first : Decoder.At Listings.machine Listings.out x y (100*(x.1+w+2)^2) := by
    simpa only [x,y,sourceFile,listedFile,List.append_assoc] using
      listSuffix p out (budgetField r k ++ (budgetField s h ++ extra))
  have second := steps y
  rw [show f y=_ from bytes p out r k s h extra kfits hfits] at second
  obtain ⟨t,ht,halt,home,data_⟩ := Decoder.thenAt first second
  refine ⟨t,?_,halt,home,data_⟩
  apply ht.trans
  change 100*(x.1+w+2)^2+1+A*(y.1+1)^e ≤ K*(n+1)^d
  rw [len,ylim]
  exact all n

/-- For all genuine values k,h the entire bounded search runs on one ordinary
physical machine, from arbitrary-width original digits to reset output tape.
Space bounds hold at each prior time and on every tape, including preparation. -/
theorem searchFile : ∃D:Decider, ∃o:Fin D.k, ∃K d:Nat,
    ∀ {w g} (p:Graph w g) (out:Fin g) (r k s h:Nat), k<2^r → h<2^s →
      let x := Fields.word (sourceFile p out r k s h)
      let space := K*(measuredCost p out r k s h+1)^d
      ∃ t, t≤(volume (w+g) k+1)*space ∧
        NativeDfsReplayExport.Saved (round original) original.found Search.width D o x t space (result (w+g) (answer p k h)) := by
  obtain ⟨P,a,A,e,front⟩ := normalizer
  obtain ⟨Q,b,B,j,request⟩ := Raw.printer
  obtain ⟨L,l,finish⟩ := after_print [false] (round original) (.var 0) original.found Search.width
  let pa : Nat→Nat := fun n=>A*(n+1)^e
  let pb : Nat→Nat := fun n=>B*(n+1)^j
  let fee : Nat→Nat := fun n=>pa n+1+pb n
  have paPoly : PolyBound pa := (PolyBound.constant A).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow e)
  have pbPoly : PolyBound pb := (PolyBound.constant B).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow j)
  have feePoly : PolyBound fee := (paPoly.add (PolyBound.constant 1)).add pbPoly
  obtain ⟨K,d,all⟩ := (PolyBound.constant L).mul ((feePoly.add (PolyBound.constant 1)).pow l)
  let D := call P a Q
  let o := slot a b
  refine ⟨D,o,K,d,?_⟩
  intro w g p out r k s h kfits hfits
  let n := measuredCost p out r k s h
  let kk := min k (w+g)
  let hh := min h w
  let xs := source p out
  let v := values xs.length w g (Code.width w g) kk hh
  let m := memory (false::xs)
  let old := iterateRows ((round original).rows v) m
  let x := Fields.word (sourceFile p out r k s h)
  have small : cost p out ≤ n := by dsimp only [n];rw [chargedLength];omega
  have boundP : pb (cost p out) ≤ pb n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have pr : Decoder.At P a x (originalInput p out k h) (pa n) := by
    simpa only [List.append_nil,List.length_nil,Nat.add_zero,if_pos rfl] using front p out r k s h [] kfits hfits
  obtain ⟨dims,prepared⟩ := request p out kk hh (min_le_right ..) (min_le_right ..)
  have fit : ∀i,v i≤fee n := by
    intro i;have h0 := dims i;change v i≤pb (cost p out) at h0;unfold fee;omega
  obtain ⟨u,price,stopped,home,words⟩ := Decoder.thenAt pr prepared
  have printed : Decoder.At D o x _ (fee n) := ⟨u,by change u≤pa n+1+pb (cost p out) at price;unfold fee;omega,stopped,home,words⟩
  obtain ⟨valid,raw,initial,clear⟩ := shape p out kk hh
  obtain ⟨rounds,cap,more,done_,report⟩ := complete_ original v p m valid raw initial
  obtain ⟨t,time,saved⟩ := finish D o x v xs (fee n) rounds fit rfl printed clear more done_
  let z := choice p kk hh
  have len : ∀q,z=some q → q.length=w+g := fun q yes=>Successor.word_length (w+g) kk q (List.mem_of_find?_eq_some yes)
  have stdout : view (old (rounds+1)) (original.found.eval v) (Search.width.eval v)=result (w+g) z :=
    report_file original v _ (w+g) z len report
  have budget : L*(fee n+1)^l≤K*(n+1)^d := all n
  have limit : rounds+2≤volume (w+g) k+1 := by
    have h0 := Nat.succ_le_succ cap
    change rounds+2≤volume (w+g) (min k (w+g))+1 at h0
    rwa [volume_clip] at h0
  refine ⟨t,time.trans (Nat.mul_le_mul limit budget),?_⟩
  change NativeDfsReplayExport.Saved _ _ _ D o x t (L*(fee n+1)^l) (view (old (rounds+1)) _ _) at saved
  rw [stdout] at saved
  obtain ⟨used,halt,head,bits⟩ := saved
  refine ⟨?_,halt,head,bits⟩
  intro q hq tape
  have visited := used q hq tape
  have increase : ((L*(fee n+1)^l:Nat):Int) ≤ ((K*(n+1)^d:Nat):Int) := by exact_mod_cast budget
  exact ⟨(neg_le_neg increase).trans visited.1,visited.2.trans increase⟩

end Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded.listSuffix
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded.listedNormalizer
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded.normalizer
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded.searchFile
