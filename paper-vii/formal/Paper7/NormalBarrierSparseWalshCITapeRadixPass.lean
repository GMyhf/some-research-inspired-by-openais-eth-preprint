import Paper7.NormalBarrierSparseWalshCITapeRadixScan
import Paper7.NormalBarrierQuotientWalshFiles

/-! The two delimiter-driven scans, end tests, three rewinds, and bank
installation run on one fixed ordinary machine. Every resulting tape
and all three head positions are specified at the halt. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TapeRadix.Native
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming QuotientRecovery.WalshTape

def raw : Files.Routine := ⟨8,device,codec.put (ready false .skip),codec.put end_⟩
def source (xs : List Glyph) := sym none (tokens xs)
theorem inside (xs : List Glyph) (i : Fin xs.length) : source xs (0+i.val)=some (xs.get i) := by
  simp [source,sym,tokens]
theorem outside (xs : List Glyph) : source xs xs.length=none := by simp [source,sym,tokens]
theorem marked (xs : List Glyph) : Files.live (tokens xs) := by
  intro d h
  obtain ⟨x,_,rfl⟩:=List.mem_map.mp h
  rfl

def endFiles (bs ds : List Digit) : Files.Layout :=
  ⟨Interpreter.pick bs.length bs.length ds.length,Interpreter.pick bs bs ds⟩

set_option maxRecDepth 8000 in
theorem switchOff (f : ℤ→Digit) (p : Phase) (n : ℤ) (out : List Digit) (endIn : f n=none) :
    Runs schema f f (frame_ false (ready false p) n 0 out) 1
      (frame_ true (ready true .skip) 0 n out) := by
  apply (single schema f f _).trans
  apply congrArg (config schema f f)
  simp [next,schema,rule,frame_,ready,endIn,displacement]

set_option maxRecDepth 8000 in
theorem switchOn (f : ℤ→Digit) (p : Phase) (n : ℤ) (out : List Digit) (endIn : f n=none) :
    Runs schema f f (frame_ true (ready true p) n n out) 1
      (frame_ true end_ n n out) := by
  apply (single schema f f _).trans
  apply congrArg (config schema f f)
  simp [next,schema,rule,frame_,ready,endIn,displacement]

set_option maxRecDepth 8000 in
theorem raw_pass (xs : List Record_) (h : ∀r∈xs,r.1≠[]) :
    let ys:=file xs; let bs:=tokens ys; let ds:=tokens (file (pass xs))
    Files.Runs raw (Files.dup bs) (endFiles bs ds) (4*ys.length+2) := by
  let ys:=file xs
  let n:=ys.length
  let f:=source ys
  let bs:=tokens ys
  let ds:=tokens (file (pass xs))
  let left:=stream false .skip ys
  let right:=stream true .skip ys
  have begin_:=scan f false .skip 0 0 [] ys (inside ys)
  have right_:=scan f true .skip 0 n (tokens left.2) ys (inside ys)
  simp only [zero_add,List.nil_append] at begin_ right_
  have mid:=switchOff f left.1 n (tokens left.2) (outside ys)
  have stop:=switchOn f right.1 n (tokens left.2++tokens right.2) (outside ys)
  have path:=((begin_.chain schema mid).chain schema right_).chain schema stop
  have emitted_ : tokens left.2++tokens right.2=ds := by
    change tokens (stream false .skip (file xs)).2++tokens (stream true .skip (file xs)).2=_
    rw [emitted false _ xs h,emitted true _ xs h]
    simp [ds,tokens,pass,file]
  have time_ : 2*ys.length+1+2*ys.length+1=4*ys.length+2:=by omega
  change run (Streaming.machine schema) (config schema f f (frame_ false (ready false .skip) 0 0 [])) _ =
    config schema f f (frame_ true end_ n n (tokens left.2++tokens right.2)) at path
  rw [emitted_,time_,←same_run] at path
  have initial : config schema f f (frame_ false (ready false .skip) 0 0 [])=Files.media (Files.dup bs) raw.entry_ := by
    apply Config.mk.injEq .. |>.mpr
    refine ⟨rfl,?_,?_⟩
    · funext i;fin_cases i <;> rfl
    · funext i z k;fin_cases i <;> rfl
  have final_ : config schema f f (frame_ true end_ n n ds)=Files.media (endFiles bs ds) raw.exit_ := by
    apply Config.mk.injEq .. |>.mpr
    refine ⟨rfl,?_,?_⟩
    · funext i;fin_cases i
      · change (n:ℤ)=(bs.length:ℤ);simp [bs,n,tokens]
      · change (n:ℤ)=(bs.length:ℤ);simp [bs,n,tokens]
      · rfl
    · funext i z k;fin_cases i <;> rfl
  have halt : device.table[code (read (config schema f f (frame_ true end_ n n ds)))]=none := by
    rw [device,halt_table];rfl
  rw [initial,final_] at path
  rw [final_] at halt
  exact ⟨_,le_rfl,path,halt⟩

def reusable := Files.seq (Files.seq (Files.seq (Files.seq raw (Files.home 0)) (Files.home 1)) (Files.home 2)) (Files.bank 2)

theorem restored (xs : List Record_) (h : ∀r∈xs,r.1≠[]) :
    Files.Runs reusable (Files.dup (tokens (file xs))) (Files.dup (tokens (file (pass xs))))
      (9*(file xs).length+14) := by
  let bs:=tokens (file xs)
  let ds:=tokens (file (pass xs))
  let n:=(file xs).length
  let F:=endFiles bs ds
  have hb:bs.length=n:=by simp [bs,tokens,n]
  have hd:ds.length=n:=by simpa [ds,tokens,n] using pass_size xs
  have h₀:=Files.rewound 0 F bs.length rfl le_rfl (marked (file xs))
  have h₁:=Files.rewound 1 (Files.atOrigin F 0) bs.length rfl le_rfl (marked (file xs))
  have h₂:=Files.rewound 2 (Files.atOrigin (Files.atOrigin F 0) 1) ds.length rfl le_rfl (marked (file (pass xs)))
  have home_ : Files.atOrigin (Files.atOrigin (Files.atOrigin F 0) 1) 2=⟨fun _=>0,F.words⟩ := by
    apply Files.Layout.mk.injEq .. |>.mpr
    refine ⟨?_,rfl⟩
    funext i;fin_cases i <;> rfl
  have room (i : Fin 3) : (F.words i).length≤(F.words 2).length := by
    fin_cases i
    · exact hb.le.trans hd.ge
    · exact hb.le.trans hd.ge
    · rfl
  have bank:=Files.install F.words 2 room (marked (file (pass xs)))
  rw [home_] at h₂
  have all_:=Files.both (Files.both (Files.both (Files.both (raw_pass xs h) h₀) h₁) h₂) bank
  change Files.Runs reusable (Files.dup bs) (Files.dup ds)
    (4*n+2+1+(bs.length+2)+1+(bs.length+2)+1+(ds.length+2)+1+(2*ds.length+2)) at all_
  rw [hb,hd,show 4*n+2+1+(n+2)+1+(n+2)+1+(n+2)+1+(2*n+2)=9*n+14 by omega] at all_
  exact all_

end Paper7.NormalBarrier.SparseWalshCI.TapeRadix.Native
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeRadix.Native.restored

