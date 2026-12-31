using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics.JointSolver;

// Brent 周期检测只保留一个检查点。块不可变，局部符号与异常落点则必须独立保存。
internal struct JointCycleDetector
{
    private SemanticMethod? _checkpoint;
    private int _round;
    private int _interval;
    private (long Pending, bool Finalize, bool Synced) _phase;

    public bool Observe(IncrementalJointWorklist worklist, int round, long pending, bool finalize, bool synced,
        out int length)
    {
        length = 0;
        // 第一轮通常已消解全部工作，避免给这些方法复制符号表。
        if (round < 2)
        {
            return false;
        }

        var current = worklist.Current;
        if (_checkpoint is not null && _phase == (pending, finalize, synced)
            && worklist.SameMethodFacts(_checkpoint)
            && !UnifiedJointSolver.HasDirtyBlocks(_checkpoint, current))
        {
            length = round - _round;
            return true;
        }

        if (_checkpoint is null || round - _round >= _interval)
        {
            _checkpoint = new SemanticMethod(current.Method, current.IsStatic, current.ReturnType, current.Parameters)
            {
                EntryBlockId = current.EntryBlockId
            };
            _checkpoint.CopyMetadataFrom(current);
            foreach (var block in current.Blocks)
            {
                _checkpoint.AddBlock(block);
            }
            _phase = (pending, finalize, synced);
            _round = round;
            _interval = _interval == 0 ? 2 : _interval * 2;
        }
        return false;
    }
}
