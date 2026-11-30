import Paper7.NativeValueMaskEntries
import Paper7.NativePrefixThreshold
import Paper7.NativePrimeAddressCodec

/-! The fresh threshold is applied after the whole ring product. The
bit addresses select the requested jet and algebra coordinate in the
actual low-endian result, including at zero coefficient width. -/
noncomputable section
namespace Paper7.NativeValueOracle.Weight
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles NativeBinary
open NativePhysicalSlots.Stream PermissionCoordinateInput CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open scoped BigOperators

def low {w:ℕ} (y:Fin w→Bool):Files.Word:=List.ofFn (fun i=>y i.rev)
theorem low_value {w:ℕ} (y:Fin w→Bool):low y=BitStream.low w (FiniteThreshold.number y) []:=by
  have h:=congrArg List.reverse (NativeRationalPrimeStar.address_word y)
  simpa only [low,NativePublicBinary.reverse_ofFn,List.reverse_reverse] using h

def label (e r i:ℕ):Files.Word:=pair (tally e) (pair (tally r) (tally i))

structure Array where
  w:ℕ
  ell:ℕ
  e:ℕ
  xs:ℕ→ℕ→FinitePrecision.Word w
  r:Fin ell
  i:Fin e
  y:Fin w→Bool

def Array.word (a:Array):Files.Word:=xBlock a.w a.ell a.e a.xs
def Array.source (a:Array):Files.Word:=pair (label a.e a.r.val a.i.val) (pair (low a.y) a.word)
def Array.verdict (a:Array):Bool:=decide (FiniteThreshold.number a.y<(a.xs a.r.val a.i.val).val)

theorem letter:Prints Array.source (fun a=>[a.verdict]):=by
  let ns:=fun a:Array=> ![a.w,a.e,a.r.val,a.i.val]
  let w:Term 4:=.var 0;let e:Term 4:=.var 1;let r:Term 4:=.var 2;let i:Term 4:=.var 3
  let off:=w.times ((r.times e).plus i)
  let F:Family 4:=.empty;let args:Fin 4→Term 4:=Term.var
  let G:=NativePrefixThreshold.program F args w off
  let p:=copy Array.source
  have hdr (j:Fin 4):Prints Array.source (fun a=>tally (ns a j)):=by
    fin_cases j
    · exact p.second.first.length_.congr (fun _=>congrArg tally List.length_ofFn)
    · exact p.first.first
    · exact p.first.second.first
    · exact p.first.second.second
  let xs:=fun a:Array=>low a.y++a.word
  have pre:=frame Array.source (by decide:4≤252) ns xs hdr (p.second.first.append p.second.second)
  obtain ⟨D,o,f,C,d,clk,got⟩:=PermissionExposedSliceFile.ordinary G (by decide) (NativePrefixThreshold.flagT w off) (.constant 1)
  apply pre.raw clk;intro a
  let v:=ns a
  let h:=a.r.val*a.e+a.i.val
  have ix:h<a.ell*a.e:=PermissionCoordinateGrid.address_lt _ _ _ _ a.r.isLt a.i.isLt
  have offset:off.eval v=a.w*h:=by simp only [off,Term.times_value,Term.plus,Term.eval,Bin.eval];rfl
  have get_:view (memory a.word) (off.eval v) (w.eval v)=encode a.w (a.xs a.r.val a.i.val):=by
    have z:=field a.w (a.ell*a.e) 0 h (fun t=>a.xs (t/a.e) (t%a.e)) (memory a.word) ix (memory_view a.word)
    have di:=digits a.r.val a.i.val a.e a.i.isLt
    rw [offset];simpa only [Nat.zero_add,h,di.1,di.2] using z
  have val_:=NativePrefixThreshold.value F args w off v a.word a.y (a.xs a.r.val a.i.val) get_
  apply (got v (xs a)).trans
  change [rows 0 (memory (low a.y++a.word)) (G.rows v) ((NativePrefixThreshold.flagT w off).eval v)]=[a.verdict]
  rw [low_value];exact congrArg (fun z=>[z]) val_

structure Test where
  z:Factors.Bank
  r:Fin z.ell
  i:Fin (PermissionModulusSchedule.degree z.s)
  y:Fin z.w→Bool

def Test.array (t:Test):Array:=⟨t.z.w,t.z.ell,PermissionModulusSchedule.degree t.z.s,
  PermissionJetRingRegisters.array _ (PermissionModulusLift.monic t.z.s) (NativeDfsLagrange.Original.real_degree t.z.s) (∏i,t.z.factor i),t.r,t.i,t.y⟩
def Test.meta (t:Test):Files.Word:=pair (label t.array.e t.r.val t.i.val) (low t.y)
def Test.source (t:Test):Files.Word:=pair t.meta t.z.staged

theorem after_product:Computes Test.source (fun t=>[t.array.verdict]):=by
  have p:=copy Test.source
  have word:Computes Test.source (fun t=>t.array.word):=p.second.computes.then_ (Factors.product_file.reindex Test.z)
  have prepared:Computes Test.source (fun t=>t.array.source):=p.first.first.computes.both (p.first.second.computes.both word)
  exact prepared.then_ (letter.computes.reindex Test.array)

end Paper7.NativeValueOracle.Weight
#print axioms Paper7.NativeValueOracle.Weight.after_product
