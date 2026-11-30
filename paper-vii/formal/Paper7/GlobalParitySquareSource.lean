import Paper7.DNNFExplicitPinnedSource

/-! Detect the only candidate dimension from the real length of a binary
adjacency word. Every following public read plan sees the two literal
constant cells and exactly the original row-major entries. -/
namespace Paper7.GlobalParitySquareSource
open WordSimulation WordSimulation.Bitonic.PublicTrace
open MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open PackedLog.Reply.PublicFile ReductionLanguages CircuitLanguages CircuitLanguages.Preparation
open DNNF.Explicit.PinnedFile
def selected_ (p:ReadPlan 2):ReadPlan 1:=.each_ (lengthTerm.plus (.constant 1)) (.when_ (.eq (index.times index) lengthTerm.up) p .none_)
def source (p:ReadPlan 2):Source 1:=combine (only (Static.constant lengthTerm true)) (selected_ p).asSource
def env (d:ℕ):Fin 2→ℕ:=extend (fun _:Fin 1=>d*d) d
def input (d:ℕ) (x:Fin (d*d)→Bool):Input:=⟨d*d,x⟩
def ram (d:ℕ) (x:Fin (d*d)→Bool):=writeRow 0 (Streaming.sym false (Fields.bits (input d x))) (constantRow (d*d) true)
theorem bits_ (p:ReadPlan 2) (d:ℕ) (x:Fin (d*d)→Bool):Raw.original (source p) (input d x)=p.bits (env d) (ram d x):=by
  classical
  let v:Fin 1→ℕ:=fun _=>d*d;let m:=Streaming.sym false (Fields.bits (input d x));let M:=ram d x
  have seed:result ((only (Static.constant lengthTerm true)).chunks v) m=(M,[]):=rfl
  have choose:(selected_ p).bits v M=p.bits (env d) M:=by
    rw [selected_,each_bits];change (List.range (d*d+1)).flatMap _=_
    have inside:d<d*d+1:=by
      cases d with
      | zero=>decide
      | succ d=>exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos d))
    calc
      _=(List.range (d*d+1)).flatMap (fun j=>if j=d then p.bits (extend v j) M else []):=by
        apply List.flatMap_congr;intro j _;rw [selected]
        simp only [Test.holds,Term.times_value,index_value,Term.lifted]
        change (if j*j=d*d then _ else _) = _
        by_cases eq:j=d
        · rw [if_pos eq,if_pos (congrArg (fun u:ℕ=>u*u) eq)]
        · rw [if_neg eq,if_neg (fun h=>eq ((mul_self_inj (Nat.zero_le j) (Nat.zero_le d)).mp h))];rfl
      _=_:=one_at _ _ inside _
  have pick:=ReadPlan.read_all (selected_ p) v M;change result _ M=(M,(selected_ p).bits v M) at pick
  rw [choose] at pick
  change (result ((only (Static.constant lengthTerm true)).chunks v++(selected_ p).asSource.chunks v) m).2=_
  rw [joined,seed];exact congrArg Prod.snd pick
theorem cells (d:ℕ) (x:Fin (d*d)→Bool):ram d x (d*d:ℕ)=true ∧ ram d x (d*d+1:ℕ)=false ∧ ∀j:Fin (d*d),ram d x j.val=x j:=by
  let y:=input d x;let m:=Streaming.sym false (Fields.bits y)
  have prev (j:ℕ) (off:j≠d*d):ram d x j=m j:=other_write m _ j off
  have raw (j:ℕ):m j=TrackLoad.valbit y j:=(TrackLoad.list_value y j).symm
  refine ⟨(last_write m _).trans (read_constant ..),?_,?_⟩
  · rw [prev _ (by omega),raw];apply dif_neg;rintro ⟨_,h⟩;change d*d+1<d*d at h;omega
  · intro j;rw [prev _ (Nat.ne_of_lt j.isLt),raw]
    change (if h:0≤((j.val:ℕ):ℤ) ∧ ((j.val:ℕ):ℤ).toNat<d*d then x ⟨_,h.2⟩ else false)=_
    rw [dif_pos ⟨Int.ofNat_zero_le _,j.isLt⟩];rfl
#print axioms bits_
#print axioms cells
end Paper7.GlobalParitySquareSource
