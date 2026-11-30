import Paper7.NormalBarrierSparseWalshCITapeSavedSource
import Paper7.NormalBarrierSparseWalshCITapeFieldFile
import Paper7.NormalBarrierSparseWalshCITapeLinearPipeline

/-! The single original circuit/cap input produces standard signed
coefficient records carrying that source, the subtransform width,
the actual channel number, and a binary bin address. No transformer
is ever given a bin table or a precomputed transform as input. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSeed
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier QuotientRecovery TraceSlices FastWalsh WalshTape Condenser Storage MainUniform MainUniform.Numbers

def fieldsOf (h:X B→Bool):List Word:=(cube B).map (fun a=>SignedGroup.word (B+1) (coefficient (indicator h) a))
theorem fields_file (h:X B→Bool):(fieldsOf h).flatten=TapeCoefficient.file h := by
  simp only [fieldsOf,TapeCoefficient.file,TapeCoefficient.payload,List.flatMap_def,List.map_map,Function.comp_def,SignedGroup.word]
def Origin.rawFields (p:Origin) (t:ℕ):List (List Word):=
  (TapeMeasure.channels (2^(p.degree t)) p.v).map (fun z=>fieldsOf (fun a=>extended (predicate p.c) (matrixAddress (p.lib t)[z.1.val] z.2 a)))
theorem raw_spectra (p:Origin) (t:ℕ):
    Scratch.Map.records ((p.rawFields t).map List.flatten)=p.spectra t := by
  simp only [Origin.rawFields,Origin.spectra,TapePoint.spectra,List.map_map,Function.comp_def,fields_file];rfl

theorem data_width (p:Origin) (t:ℕ) (r:List Word) (mem:r∈p.rawFields t) (x:Word) (item:x∈r):x.length=p.B t+1 := by
  obtain ⟨z,_,rfl⟩:=List.mem_map.mp mem
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp item
  exact NativeBinary.encode_length _
theorem channels_count (p:Origin) (t:ℕ):(p.rawFields t).length=2^(p.degree t)*(p.v+1):=by
  simp only [Origin.rawFields,List.length_map,TapeMeasure.channel_length]
def Origin.initialRows (p:Origin) (t:ℕ):=
  RecordScan.file (FieldScan.code (FieldScan.init p.source (p.B t))) (HeaderScan.tokens ((p.rawFields t).map List.flatten))
def Origin.labeled (p:Origin) (t:ℕ):=Scratch.Map.records (FieldScan.data p.source (p.B t) 0 (p.rawFields t))

theorem normalized (t:ℕ) (tp:0<t):LinearPipeline.Stage Origin.source
    (fun p=>Files.pair p.source (p.spectra t)) (fun p=>p.initialRows t) := by
  have small:=FieldScan.start_file (copy Origin.source).computes (B_ t tp)
  obtain ⟨f,real,agrees⟩:=ShortFiles.extension small
  obtain ⟨D,o,A,e,run⟩:=HeaderScan.physical f real
  refine ⟨D,o,A,e,?_⟩;intro p
  have r:=run p.source ((p.rawFields t).map List.flatten)
  rw [agrees p,raw_spectra] at r;exact r

theorem labeled_stage (t:ℕ) (tp:0<t):
    LinearPipeline.Stage Origin.source (fun p=>p.initialRows t) (fun p=>p.labeled t) := by
  obtain ⟨D,o,A,e,run⟩:=FieldScan.physical
  have num:=mul (order_ t) (plus padded_ (const Origin.source 1))
  obtain ⟨B,b,dims⟩:=LinearPipeline.shortNat (B_ t tp)
  obtain ⟨Q,q,count⟩:=LinearPipeline.shortNat num
  have poly:PolyBound (fun n=>A*(4*n+10*(B*(n+1)^b)+4*(Q*(n+1)^q)+20+1)^e):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,rate⟩:=poly
  refine ⟨D,o,K,k,?_⟩;intro p
  obtain ⟨u,ct,out⟩:=run p.source (p.B t) (p.rawFields t) (data_width p t)
  let n:=p.source.length
  have dim:p.B t≤B*(n+1)^b:=dims p
  have qs:(p.rawFields t).length≤Q*(n+1)^q:=by rw [channels_count];exact count p
  have bound:FieldScan.limit p.source (p.B t) (p.rawFields t).length+1≤4*n+10*(B*(n+1)^b)+4*(Q*(n+1)^q)+20+1:=by
    dsimp only [FieldScan.limit,n] at *;omega
  have unit:= (Nat.mul_le_mul_left A (Nat.pow_le_pow_left bound e)).trans (rate n)
  exact ⟨u,ct.trans (Nat.mul_le_mul_left _ unit),out⟩

theorem labeled_source (t:ℕ) (tp:0<t):LinearPipeline.Fast Origin.source
    (fun p=>p.labeled t) (fun p=>2^(p.B t)) :=
  LinearPipeline.compose (fun _=>Nat.two_pow_pos _) (LinearPipeline.compose (fun _=>Nat.two_pow_pos _) (SavedSource.returned t tp) (normalized t tp)) (labeled_stage t tp)

end Paper7.NormalBarrier.SparseWalshCI.TapeSeed
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.labeled_source

