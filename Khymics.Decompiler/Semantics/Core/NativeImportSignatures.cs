namespace Khymics.Decompiler.Semantics;

// Fixed native prototypes, shared by entry register analysis and stack use analysis.
internal static class NativeImportSignatures
{
    internal static bool TryGet(string symbol, out (int General, int Vector) count) =>
        Signatures.TryGetValue(symbol, out count);

    private static readonly Dictionary<string, (int General, int Vector)> Signatures = ImportArguments();

    private static Dictionary<string, (int General, int Vector)> ImportArguments()
    {
        var table = new Dictionary<string, (int, int)>(StringComparer.Ordinal);
        void Add(int general, int vector, string names)
        {
            foreach (var name in names.Split(' ', StringSplitOptions.RemoveEmptyEntries))
            {
                table[name] = (general, vector);
            }
        }

        Add(0, 0, "abort __cxa_end_catch __cxa_rethrow __stack_chk_fail __cxa_pure_virtual _ZSt9terminatev pthread_self sched_yield __errno getpid getpagesize");
        Add(1, 0, "free malloc strlen wcslen strdup _Znwm _Znam _ZdlPv _ZdaPv __cxa_allocate_exception __cxa_free_exception __cxa_begin_catch _Unwind_Resume");
        Add(1, 0, "__cxa_guard_acquire __cxa_guard_release __cxa_guard_abort pthread_mutex_lock pthread_mutex_unlock pthread_mutex_trylock pthread_mutex_destroy");
        Add(1, 0, "pthread_getspecific pthread_cond_signal pthread_cond_broadcast pthread_cond_destroy pthread_key_delete pthread_detach");
        Add(1, 0, "pthread_rwlock_rdlock pthread_rwlock_wrlock pthread_rwlock_unlock sem_post sem_wait usleep time exit getenv");
        Add(2, 0, "strcmp strcpy strchr strrchr strstr calloc realloc memalign pthread_setspecific pthread_equal pthread_cond_wait pthread_mutex_init pthread_cond_init");
        Add(2, 0, "pthread_key_create pthread_once pthread_join pthread_kill clock_gettime gettimeofday nanosleep box unbox");
        Add(3, 0, "memcpy memmove memset memcmp memchr strncmp strncpy strlcpy wmemcpy wmemmove wmemset wmemcmp __cxa_throw __cxa_atexit pthread_cond_timedwait posix_memalign");
        Add(4, 0, "qsort");
        Add(5, 0, "bsearch");
        Add(0, 1, "acos acosf asin asinf atan atanf acosh acoshf asinh asinhf atanh atanhf cos cosf cosh coshf exp exp2 exp2f expf log log10 log10f log2 logb logf sin sinf sinh sinhf tan tanf tanh tanhf cbrt cbrtf ceil ceilf floor floorf round roundf trunc truncf sqrt sqrtf fabs fabsf");
        Add(0, 2, "atan2 atan2f fmod fmodf pow powf hypot hypotf");
        Add(1, 1, "ldexp ldexpf scalbn scalbnf modf modff frexp frexpf");
        Add(2, 1, "sincos sincosf");
        return table;
    }
}
