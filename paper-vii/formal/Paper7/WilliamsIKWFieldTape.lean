import Paper7.WilliamsIKWValueTape
import Paper7.WilliamsIKWFiberCircuit

noncomputable section
namespace Paper7.WilliamsIKW.FieldTape
open MainUniform MainUniform.Numbers MainUniform.Labels MainUniform.SumDispatch
open NativeDfsControl NativeDfsControl.Files WilliamsTableau Fiber FiniteThreshold
open scoped BigOperators
def grid (Q m:ℕ) [NeZero Q]:Fin (Q^m)≃(Fin m→ZMod Q):=
  (finFunctionFinEquiv.symm:Fin (Q^m)≃(Fin m→Fin Q)).trans
    ((Equiv.refl (Fin m)).arrowCongr (ZMod.finEquiv Q).toEquiv)
theorem representative (Q:ℕ) [NeZero Q] (a:Fin Q):((ZMod.finEquiv Q) a).val=a.val:=by
  cases Q with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ Q=>rfl
theorem grid_value (Q m:ℕ) [NeZero Q] (i:Fin (Q^m)) (j:Fin m):
    (grid Q m i j).val=(i.val/Q^j.val)%Q:=representative Q _
theorem binary_width {α:Type} {s:α→Files.Word} {Q:α→ℕ} (pos:∀x,0<Q x) (q:N s Q):N s (bits∘Q):=by
  apply (Schedule.log_ s (fun x=>Q x+1) (fun _=>Nat.succ_pos _) (plus q (const s 1))).congr
  intro x;exact congrArg tally (NativeValueOracle.field_width _ (Nat.ne_of_gt (pos x)))
theorem cell_file {α:Type} {s:α→Files.Word} (Q m cap:α→ℕ) (i:(x:α)→Fin (Q x^m x)) (j:(x:α)→Fin (m x))
    (pos:∀x,0<Q x) (enough:∀x,Q x^m x≤cap x)
    (q:N s Q) (room:N s cap) (addr:N s (fun x=>(i x).val)) (index:N s (fun x=>(j x).val)):
    N s (fun x=>((i x).val/Q x^(j x).val)%Q x):=by
  have p:=TupleWords.Grid.power s Q (fun x=>(j x).val) cap pos
    (fun x=>(Nat.pow_le_pow_right (pos x) (j x).isLt.le).trans (enough x)) q index room
  exact rem_ (quot addr p (fun x=>pow_pos (pos x) _)) q pos

theorem payload_bytes {Q:ℕ} [NeZero Q] (u:Fin m→ZMod Q) (v:ZMod Q):
    List.ofFn (payload u v)=CircuitEncoding.Code.field (bits Q) v.val++
      (List.ofFn (fun j=>CircuitEncoding.Code.field (bits Q) (u j).val)).flatten:=by
  rw [List.ofFn_mul]
  have eval_ (a:Fin (m+1)) (b:Fin (bits Q)):payload u v (finProdFinEquiv (a,b))=
      digits (bits Q) ((Fin.cons (α:=fun _:Fin (m+1)=>ZMod Q) v u) a).val b:=by
    unfold payload;rw [Equiv.symm_apply_apply]
  have row (a:Fin (m+1)): (List.ofFn (fun b:Fin (bits Q)=>payload u v (finProdFinEquiv (a,b))))=
      CircuitEncoding.Code.field (bits Q) ((Fin.cons (α:=fun _:Fin (m+1)=>ZMod Q) v u) a).val:=
    congrArg List.ofFn (funext (eval_ a))
  have index (a:Fin (m+1)) (b:Fin (bits Q)) (h): (⟨a.val*bits Q+b.val,h⟩:Fin (Width m Q))=
      finProdFinEquiv (a,b):=by apply Fin.ext;change a.val*bits Q+b.val=b.val+bits Q*a.val;ring 
  simp_rw [index,row];rw [List.ofFn_succ,List.flatten_cons];rfl
def bytes (Q:ℕ) (z:Fin m→ℕ) (y:ℕ):Files.Word:=
  CircuitEncoding.Code.field (bits Q) y++(List.ofFn (fun j=>CircuitEncoding.Code.field (bits Q) (z j))).flatten
theorem written {α:Type} {s:α→Files.Word} (Q m y:α→ℕ) (z:(x:α)→Fin (m x)→ℕ)
    (pos:∀x,0<Q x) (fits:∀x,y x<Q x) (small:∀x j,z x j<Q x) (q:N s Q) (size_:N s m) (val:N s y)
    (zs:N (key s (n:=m)) (fun t=>z t.1 t.2)):Computes s (fun x=>bytes (Q x) (z x) (y x)):=by
  have w:=binary_width pos q
  have upper (x:α):Q x≤2^(bits (Q x)):=(Nat.lt_log2_self (n:=Q x)).le
  have first:=WilliamsTableau.Fields.unary (fun x=>(fits x).trans_le (upper x)) w val
  have width:N (key s (n:=m)) (fun t=>bits (Q t.1)):=(source s m).then_ (w.reindex Sigma.fst)
  have record:=WilliamsTableau.Fields.unary (fun t:Item m=>(small t.1 t.2).trans_le (upper t.1)) width zs
  exact first.append (Records.joined_ s m (fun x j=>CircuitEncoding.Code.field (bits (Q x)) (z x j)) size_ record)
end Paper7.WilliamsIKW.FieldTape
#print axioms Paper7.WilliamsIKW.FieldTape.grid_value
#print axioms Paper7.WilliamsIKW.FieldTape.payload_bytes
